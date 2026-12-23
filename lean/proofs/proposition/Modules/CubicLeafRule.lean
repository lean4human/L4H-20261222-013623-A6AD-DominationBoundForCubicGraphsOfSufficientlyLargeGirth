import DominationStatement
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

namespace CubicLeafRule

open SimpleGraph

variable {V : Type}

def closedNeighborhood (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | v ∈ S ∨ ∃ u ∈ S, G.Adj v u}

def chosen (G : SimpleGraph V) (R : Set V) : Set V :=
  {v | v ∈ R ∧
    (¬ (∃ u, G.Adj v u ∧ u ∈ R) ∨
      ∃ u, (G.Adj v u ∧ u ∈ R) ∧ ∃! w, G.Adj u w ∧ w ∈ R)}

def remaining (G : SimpleGraph V) (seeds : Set V) : ℕ → Set V
  | 0 => (closedNeighborhood G seeds)ᶜ
  | t + 1 =>
    let R := remaining G seeds t
    R \ closedNeighborhood G (chosen G R)

def selectedBefore (G : SimpleGraph V) (seeds : Set V) (rounds : ℕ) : Set V :=
  {v | v ∈ seeds ∨ ∃ t < rounds, v ∈ chosen G (remaining G seeds t)}

def leafRule (G : SimpleGraph V) (seeds : Set V) (rounds : ℕ) : Set V :=
  selectedBefore G seeds rounds ∪ remaining G seeds rounds

private theorem closedNeighborhood_mono (G : SimpleGraph V) {S T : Set V} (h : S ⊆ T) :
    closedNeighborhood G S ⊆ closedNeighborhood G T := by
  intro v hv
  rcases hv with hv | ⟨u, hu, hAdj⟩
  · exact Or.inl (h hv)
  · exact Or.inr ⟨u, h hu, hAdj⟩

private theorem selectedBefore_step (G : SimpleGraph V) (seeds : Set V) (t : ℕ) :
    selectedBefore G seeds t ⊆ selectedBefore G seeds (t + 1) := by
  intro v hv
  rcases hv with hv | ⟨j, hj, hChosen⟩
  · exact Or.inl hv
  · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self t), hChosen⟩

private theorem removed_is_dominated (G : SimpleGraph V) (seeds : Set V) (t : ℕ) {v : V}
    (h : v ∉ remaining G seeds t) : v ∈ closedNeighborhood G (selectedBefore G seeds t) := by
  classical
  induction t with
  | zero =>
    exact closedNeighborhood_mono G (fun _ hu => Or.inl hu)
      (by simpa only [remaining, Set.mem_compl_iff, not_not] using h)
  | succ t ih =>
    by_cases hr : v ∈ remaining G seeds t
    · have hNow : v ∈ closedNeighborhood G (chosen G (remaining G seeds t)) :=
        by simpa only [remaining, Set.mem_sdiff, hr, true_and, not_not] using h
      exact closedNeighborhood_mono G (fun _ hu => Or.inr ⟨t, Nat.lt_succ_self t, hu⟩) hNow
    · exact closedNeighborhood_mono G (selectedBefore_step G seeds t) (ih hr)

/-- Each outcome gives a dominating set. The last step selects all survivors. -/
theorem leafRule_dominates (G : SimpleGraph V) (seeds : Set V) (t : ℕ) (v : V)
    (h : v ∉ leafRule G seeds t) : ∃ u ∈ leafRule G seeds t, G.Adj v u := by
  have hOld : v ∉ selectedBefore G seeds t := fun hv => h (Or.inl hv)
  have hRemain : v ∉ remaining G seeds t := fun hv => h (Or.inr hv)
  rcases removed_is_dominated G seeds t hRemain with hv | ⟨u, hu, hAdj⟩
  · exact (hOld hv).elim
  · exact ⟨u, Or.inl hu, hAdj⟩

/-- Seed labels agree through the boundary, and incident edges agree at
every vertex strictly inside the radius, measured in the reference graph. -/
structure Agreement (G H : SimpleGraph V) (root : V) (radius : ℕ) (S T : Set V) : Prop where
  membership : ∀ u, G.edist root u ≤ radius → (u ∈ S ↔ u ∈ T)
  adjacency : ∀ u, G.edist root u < radius → ∀ v, G.Adj u v ↔ H.Adj u v

variable {G H : SimpleGraph V} {root : V} {S T : Set V} {r s : ℕ}

private theorem distance_le_add {u v w : V} {a b : ℕ}
    (ha : G.edist u v ≤ a) (hb : G.edist v w ≤ b) : G.edist u w ≤ (a + b : ℕ) := by
  rw [Nat.cast_add]
  exact G.edist_triangle.trans (add_le_add ha hb)

private theorem distance_lt_add {u v w : V} {a b : ℕ}
    (ha : G.edist u v ≤ a) (hb : G.edist v w < b) : G.edist u w < (a + b : ℕ) := by
  rw [Nat.cast_add]
  exact G.edist_triangle.trans_lt
    (ENat.add_lt_add_of_le_of_lt (ha.trans_lt (ENat.natCast_lt_top a)).ne ha hb)

theorem Agreement.restrict (h : Agreement G H root s S T) (hrs : r ≤ s) :
    Agreement G H root r S T :=
  ⟨fun u hu => h.membership u (hu.trans (Nat.cast_le.mpr hrs)),
    fun u hu => h.adjacency u (hu.trans_le (Nat.cast_le.mpr hrs))⟩

theorem Agreement.shift (h : Agreement G H root s S T) {u : V} {a : ℕ}
    (hu : G.edist root u ≤ a) (has : a + r ≤ s) : Agreement G H u r S T := by
  refine ⟨fun v hv => h.membership v ((distance_le_add hu hv).trans (Nat.cast_le.mpr has)),
    fun v hv => h.adjacency v ((distance_lt_add hu hv).trans_le (Nat.cast_le.mpr has))⟩

private theorem root_member (h : Agreement G H root r S T) : root ∈ S ↔ root ∈ T :=
  h.membership root (by simp)

private theorem edge_at_root (h : Agreement G H root 1 S T) (u : V) :
    G.Adj root u ↔ H.Adj root u :=
  h.adjacency root (by simp) u

private theorem closed_membership (h : Agreement G H root 1 S T) :
    root ∈ closedNeighborhood G S ↔ root ∈ closedNeighborhood H T := by
  change (root ∈ S ∨ ∃ u ∈ S, G.Adj root u) ↔ (root ∈ T ∨ ∃ u ∈ T, H.Adj root u)
  refine or_congr (root_member h) (exists_congr fun u => ?_)
  have he := edge_at_root h u
  constructor
  · rintro ⟨hu, ha⟩
    exact ⟨(h.membership u (le_of_eq (edist_eq_one_iff_adj.mpr ha))).mp hu, he.mp ha⟩
  · rintro ⟨hu, ha⟩
    have hg := he.mpr ha
    exact ⟨(h.membership u (le_of_eq (edist_eq_one_iff_adj.mpr hg))).mpr hu, hg⟩

private theorem residual_neighbor (h : Agreement G H root 1 S T) (u : V) :
    (G.Adj root u ∧ u ∈ S) ↔ (H.Adj root u ∧ u ∈ T) := by
  have he := edge_at_root h u
  constructor
  · rintro ⟨ha, hu⟩
    exact ⟨he.mp ha, (h.membership u (le_of_eq (edist_eq_one_iff_adj.mpr ha))).mp hu⟩
  · rintro ⟨ha, hu⟩
    have hg := he.mpr ha
    exact ⟨hg, (h.membership u (le_of_eq (edist_eq_one_iff_adj.mpr hg))).mpr hu⟩

private theorem chosen_membership (h : Agreement G H root 2 S T) :
    root ∈ chosen G S ↔ root ∈ chosen H T := by
  have hNeighbors := residual_neighbor (h.restrict (by decide : 1 ≤ 2))
  have hLeaf {u : V} (hu : G.Adj root u) :
      (∃! w, G.Adj u w ∧ w ∈ S) ↔ (∃! w, H.Adj u w ∧ w ∈ T) := by
    have hDist : G.edist root u ≤ (1 : ℕ) := le_of_eq (edist_eq_one_iff_adj.mpr hu)
    exact existsUnique_congr (residual_neighbor (h.shift hDist (by decide : 1 + 1 ≤ 2)))
  change (root ∈ S ∧ (¬ (∃ u, G.Adj root u ∧ u ∈ S) ∨
    ∃ u, (G.Adj root u ∧ u ∈ S) ∧ ∃! w, G.Adj u w ∧ w ∈ S)) ↔ _
  refine and_congr (root_member h) (or_congr (not_congr (exists_congr hNeighbors)) ?_)
  refine exists_congr fun u => ?_
  constructor
  · rintro ⟨hu, hl⟩
    exact ⟨(hNeighbors u).mp hu, (hLeaf hu.1).mp hl⟩
  · rintro ⟨hu, hl⟩
    have hg := (hNeighbors u).mpr hu
    exact ⟨hg, (hLeaf hg.1).mpr hl⟩

private theorem remaining_membership (t : ℕ) (h : Agreement G H root (1 + 3 * t) S T) :
    root ∈ remaining G S t ↔ root ∈ remaining H T t := by
  induction t generalizing root with
  | zero =>
    simpa only [remaining, Set.mem_compl_iff] using not_congr (closed_membership h)
  | succ t ih =>
    have hR : Agreement G H root 3 (remaining G S t) (remaining H T t) := by
      refine ⟨fun u hu => ih (h.shift hu (by omega)), (h.restrict (by omega)).adjacency⟩
    have hChoice : Agreement G H root 1 (chosen G (remaining G S t)) (chosen H (remaining H T t)) :=
      ⟨fun u hu => chosen_membership (hR.shift hu (by decide : 1 + 2 ≤ 3)),
        (hR.restrict (by decide : 1 ≤ 3)).adjacency⟩
    simpa only [remaining, Set.mem_sdiff] using
      and_congr (root_member hR) (not_congr (closed_membership hChoice))

/-- After t rounds, seeds through radius 1+3t and edges incident to the
interior determine the output at the root. This allows different graphs
outside the ball, in addition to different seed labels outside it. -/
theorem leafRule_local (t : ℕ) (h : Agreement G H root (1 + 3 * t) S T) :
    root ∈ leafRule G S t ↔ root ∈ leafRule H T t := by
  have hEarlier (j : ℕ) (hj : j < t) :
      root ∈ chosen G (remaining G S j) ↔ root ∈ chosen H (remaining H T j) := by
    apply chosen_membership
    refine ⟨fun u hu => remaining_membership j (h.shift hu (by omega)),
      (h.restrict (by omega : 2 ≤ 1 + 3 * t)).adjacency⟩
  change ((root ∈ S ∨ ∃ j < t, root ∈ chosen G (remaining G S j)) ∨
      root ∈ remaining G S t) ↔ _
  exact or_congr (or_congr (root_member h) (exists_congr fun j => and_congr_right (hEarlier j)))
    (remaining_membership t h)

end CubicLeafRule
