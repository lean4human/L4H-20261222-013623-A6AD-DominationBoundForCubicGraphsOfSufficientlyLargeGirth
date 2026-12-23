import CubicLeafRule

namespace CubicLeafRule.LeafRound

open SimpleGraph

variable {V : Type} (G : SimpleGraph V) (R : Set V)

/-- Adjacency to a vertex still present before the round. -/
def Active (u v : V) : Prop := G.Adj u v ∧ v ∈ R

/-- A residual neighbor other than the given parent. -/
def Child (p u v : V) : Prop := Active G R u v ∧ v ≠ p

def BranchA (p u : V) : Prop := ∃ v, Child G R p u v

def BranchB (p u : V) : Prop :=
  BranchA G R p u ∧ ∀ v, Child G R p u v → BranchA G R u v

def BranchC (p u : V) : Prop :=
  BranchA G R p u ∧ ∀ v, Child G R p u v → BranchB G R u v

def survivors : Set V := R \ closedNeighborhood G (chosen G R)

theorem remaining_succ (S : Set V) (t : ℕ) :
    remaining G S (t + 1) = survivors G (remaining G S t) := rfl

variable {G R} {p u v : V}

private theorem unique_active_iff (hp : Active G R u p) :
    (∃! v, Active G R u v) ↔ ¬ BranchA G R p u := by
  constructor
  · rintro ⟨z, _, hUnique⟩ ⟨v, hv, hne⟩
    exact hne ((hUnique v hv).trans (hUnique p hp).symm)
  · intro h
    classical
    refine ⟨p, hp, fun v hv => ?_⟩
    exact by_contra fun hne => h ⟨v, hv, hne⟩

/-- A present vertex avoids selection if it has a neighbor and none of its neighbors is a leaf. -/
theorem not_chosen_iff (hu : u ∈ R) :
    u ∉ chosen G R ↔ (∃ v, Active G R u v) ∧ ∀ v, Active G R u v → BranchA G R u v := by
  classical
  change ¬ (u ∈ R ∧ (¬ (∃ v, Active G R u v) ∨
      ∃ v, Active G R u v ∧ ∃! w, Active G R v w)) ↔ _
  constructor
  · intro h
    refine ⟨not_not.mp (fun hEmpty => h ⟨hu, Or.inl hEmpty⟩), fun v hv => ?_⟩
    have hu' : Active G R v u := ⟨hv.1.symm, hu⟩
    by_contra hNoBranch
    exact h ⟨hu, Or.inr ⟨v, hv, (unique_active_iff hu').mpr hNoBranch⟩⟩
  · rintro ⟨hNonempty, hNoLeaf⟩ ⟨_, h | ⟨v, hv, hUnique⟩⟩
    · exact h hNonempty
    · have hu' : Active G R v u := ⟨hv.1.symm, hu⟩
      exact (unique_active_iff hu').mp hUnique (hNoLeaf v hv)

private theorem not_chosen_with_parent (hu : u ∈ R) (hp : Active G R u p) :
    u ∉ chosen G R ↔ BranchA G R u p ∧ ∀ v, Child G R p u v → BranchA G R u v := by
  rw [not_chosen_iff hu]
  constructor
  · intro h
    exact ⟨h.2 p hp, fun v hv => h.2 v hv.1⟩
  · rintro ⟨hParent, hOther⟩
    refine ⟨⟨p, hp⟩, fun v hv => ?_⟩
    classical
    by_cases h : v = p
    · simpa [h] using hParent
    · exact hOther v ⟨hv, h⟩

private theorem survivors_iff : u ∈ survivors G R ↔
    u ∈ R ∧ u ∉ chosen G R ∧ ∀ v, Active G R u v → v ∉ chosen G R := by
  change (u ∈ R ∧ ¬ (u ∈ chosen G R ∨ ∃ v ∈ chosen G R, G.Adj u v)) ↔ _
  constructor
  · rintro ⟨hu, h⟩
    exact ⟨hu, fun hu' => h (Or.inl hu'), fun v hv hc => h (Or.inr ⟨v, hc, hv.1⟩)⟩
  · rintro ⟨hu, hNotChosen, hNeighbors⟩
    refine ⟨hu, ?_⟩
    rintro (h | ⟨v, hv, hAdj⟩)
    · exact hNotChosen h
    · exact hNeighbors v ⟨hAdj, hv.1⟩ hv

/-- The parent condition in `BranchB` and `BranchC` is omitted when testing the root itself.
The root survives exactly when it has at least two active neighbors, all satisfying `BranchB`. -/
theorem root_survives_iff : u ∈ survivors G R ↔
    u ∈ R ∧ (∃ v, Active G R u v ∧ BranchA G R v u) ∧
    ∀ v, Active G R u v → BranchB G R u v := by
  rw [survivors_iff]
  constructor
  · rintro ⟨hu, hRoot, hNeighbors⟩
    have hRoot' := (not_chosen_iff hu).mp hRoot
    have hBranches (v : V) (hv : Active G R u v) :=
      (not_chosen_with_parent hv.2 ⟨hv.1.symm, hu⟩).mp (hNeighbors v hv)
    obtain ⟨v, hv⟩ := hRoot'.1
    exact ⟨hu, ⟨v, hv, (hBranches v hv).1⟩,
      fun w hw => ⟨hRoot'.2 w hw, (hBranches w hw).2⟩⟩
  · rintro ⟨hu, ⟨v, hv, w, hw, hwv⟩, hBranches⟩
    have hTwo (z : V) : BranchA G R z u := by
      classical
      by_cases hz : v = z
      · exact ⟨w, hw, hz ▸ hwv⟩
      · exact ⟨v, hv, hz⟩
    refine ⟨hu, (not_chosen_iff hu).mpr ⟨⟨v, hv⟩, fun z hz => (hBranches z hz).1⟩,
      fun z hz => ?_⟩
    exact (not_chosen_with_parent hz.2 ⟨hz.1.symm, hu⟩).mpr ⟨hTwo z, (hBranches z hz).2⟩

/-- With its parent alive, an active child survives exactly when its branch satisfies `BranchC`. -/
theorem child_survives_iff (hu : u ∈ survivors G R) (hv : Active G R u v) :
    v ∈ survivors G R ↔ BranchC G R u v := by
  obtain ⟨huActive, huNotChosen, hRootNeighbors⟩ := survivors_iff.mp hu
  have hvNotChosen := hRootNeighbors v hv
  have hBefore := (root_survives_iff.mp hu).2.2 v hv
  have huNeighbor : Active G R v u := ⟨hv.1.symm, huActive⟩
  rw [survivors_iff]
  constructor
  · rintro ⟨_, _, hNeighbors⟩
    refine ⟨hBefore.1, fun w hw => ⟨hBefore.2 w hw, ?_⟩⟩
    have hChild := hNeighbors w hw.1
    exact ((not_chosen_with_parent hw.1.2 ⟨hw.1.1.symm, hv.2⟩).mp hChild).2
  · rintro ⟨_, hNext⟩
    refine ⟨hv.2, hvNotChosen, fun w hw => ?_⟩
    classical
    by_cases h : w = u
    · simpa [h] using huNotChosen
    · exact (not_chosen_with_parent hw.2 ⟨hw.1.symm, hv.2⟩).mpr
        ⟨⟨u, huNeighbor, Ne.symm h⟩, (hNext w ⟨hw, h⟩).2⟩

end CubicLeafRule.LeafRound
