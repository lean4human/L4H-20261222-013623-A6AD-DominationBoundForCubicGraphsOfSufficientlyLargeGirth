import AddressBranch

namespace CubicLeafRule.AddressRoot

open ReferenceTree AddressGraph AddressBranch BranchLaw


variable {depth : ℕ}

abbrev RootBranches (n : ℕ) := Fin 3 → Option (BranchLaw.Tree n)

def first (h : 0 < depth) (b : Fin 3) : Address depth := node b (emptyPath h)

noncomputable def slots (R : Set (Address depth)) (h : 0 < depth) (n : ℕ) : RootBranches n :=
  fun b => branch R b n (emptyPath h)

open Classical in
noncomputable def forest (R : Set (Address depth)) (h : 0 < depth) (n : ℕ) :
    Option (RootBranches n) := if none ∈ R then some (slots R h n) else none

def twoPresent {n : ℕ} (old : RootBranches n) : Prop :=
  ∃ b c, b ≠ c ∧ (old b).isSome ∧ (old c).isSome

def survivingRoot {n : ℕ} (old : RootBranches (n + 3)) : Prop :=
  twoPresent old ∧ ∀ b t, old b = some t → eventB t

def selectingRoot {n : ℕ} (old : RootBranches (n + 1)) : Prop :=
  ¬ ((∃ b, (old b).isSome) ∧ ∀ b t, old b = some t → eventA t)

open Classical in
noncomputable def step (n : ℕ) (old : RootBranches (n + 3)) : Option (RootBranches n) :=
  if survivingRoot old then some (fun b => (old b).bind (updateChild n)) else none

private theorem first_injective (h : 0 < depth) : Function.Injective (first h) :=
  fun _ _ he => congrArg Prod.fst (Option.some.inj he)

private theorem slot_isSome (R : Set (Address depth)) (h : 0 < depth) (n : ℕ) (b : Fin 3) :
    (slots R h n b).isSome ↔ first h b ∈ R := by
  classical
  by_cases hb : first h b ∈ R
  · simp [slots, branch_of_mem hb, hb]
  · simp [slots, branch_of_notMem hb, hb]

private theorem active_iff (R : Set (Address depth)) (h : 0 < depth) (v : Address depth) :
    LeafRound.Active (AddressGraph.graph depth) R none v ↔ ∃ b, v = first h b ∧ v ∈ R := by
  unfold LeafRound.Active
  rw [root_neighbors h]
  exact exists_and_right.symm

private theorem active_first {R : Set (Address depth)} {h : 0 < depth} {b : Fin 3}
    (hb : first h b ∈ R) : LeafRound.Active (AddressGraph.graph depth) R none (first h b) :=
  (active_iff R h _).mpr ⟨b, rfl, hb⟩

private theorem twoNeighbors_iff (R : Set (Address depth)) (h : 0 < depth) (n : ℕ) :
    (∃ v, LeafRound.Active (AddressGraph.graph depth) R none v ∧
      LeafRound.BranchA (AddressGraph.graph depth) R v none) ↔ twoPresent (slots R h n) := by
  constructor
  · rintro ⟨v, hv, w, hw, hNe⟩
    obtain ⟨b, rfl, hb⟩ := (active_iff R h v).mp hv
    obtain ⟨c, rfl, hc⟩ := (active_iff R h w).mp hw
    exact ⟨b, c, fun he => hNe (congrArg (first h) he.symm),
      (slot_isSome R h n b).mpr hb, (slot_isSome R h n c).mpr hc⟩
  · rintro ⟨b, c, hNe, hb, hc⟩
    exact ⟨first h b, active_first ((slot_isSome R h n b).mp hb), first h c,
      active_first ((slot_isSome R h n c).mp hc), fun he => hNe ((first_injective h he).symm)⟩

private theorem neighborsView {R : Set (Address depth)} {h : 0 < depth} {n : ℕ}
    (P : Address depth → Prop) (Q : BranchLaw.Tree n → Prop)
    (hTest : ∀ b, P (first h b) ↔ Q (shape R b n (emptyPath h))) :
    (∀ v, LeafRound.Active (AddressGraph.graph depth) R none v → P v) ↔
      ∀ b t, slots R h n b = some t → Q t := by
  constructor
  · intro hAll b t ht
    have hb : first h b ∈ R := (slot_isSome R h n b).mp (by rw [ht]; simp)
    have hs : t = shape R b n (emptyPath h) := Option.some.inj (ht.symm.trans (branch_of_mem hb n))
    rw [hs]
    exact (hTest b).mp (hAll _ (active_first hb))
  · intro hAll v hv
    obtain ⟨b, rfl, hb⟩ := (active_iff R h v).mp hv
    exact (hTest b).mpr (hAll b _ (branch_of_mem hb n))

theorem chosen_iff (R : Set (Address depth)) (h : 0 < depth) (n : ℕ) (hFit : 1 < depth)
    (hRoot : none ∈ R) :
    none ∈ chosen (AddressGraph.graph depth) R ↔ selectingRoot (slots R h (n + 1)) := by
  have hActive : (∃ v, LeafRound.Active (AddressGraph.graph depth) R none v) ↔
      ∃ b, (slots R h (n + 1) b).isSome := by
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨b, rfl, hb⟩ := (active_iff R h v).mp hv
      exact ⟨b, (slot_isSome R h (n + 1) b).mpr hb⟩
    · rintro ⟨b, hb⟩
      exact ⟨first h b, active_first ((slot_isSome R h (n + 1) b).mp hb)⟩
  have hTest (b : Fin 3) : LeafRound.BranchA (AddressGraph.graph depth) R none (first h b) ↔
      eventA (shape R b (n + 1) (emptyPath h)) := by
    rw [← parent_emptyPath b h]
    exact branchA_shape R b n _ hFit
  rw [selectingRoot, ← neighborsView _ _ hTest, ← hActive]
  classical
  exact not_not.symm.trans (LeafRound.not_chosen_iff hRoot).not

theorem survives_iff (R : Set (Address depth)) (h : 0 < depth) (n : ℕ) (hFit : 2 < depth) :
    none ∈ LeafRound.survivors (AddressGraph.graph depth) R ↔
      none ∈ R ∧ survivingRoot (slots R h (n + 3)) := by
  rw [LeafRound.root_survives_iff, survivingRoot, twoNeighbors_iff R h (n + 3)]
  have hTest (b : Fin 3) : LeafRound.BranchB (AddressGraph.graph depth) R none (first h b) ↔
      eventB (shape R b (n + 3) (emptyPath h)) := by
    rw [← parent_emptyPath b h]
    exact branchB_shape R b (n + 1) _ hFit
  rw [neighborsView _ _ hTest]

/-- The root's actual ordered forest satisfies the same transition as the abstract root
model. The three positions are preserved from the reference root's original branches. -/
theorem forest_survivors (R : Set (Address depth)) (h : 0 < depth) (n : ℕ)
    (hFit : n + 3 < depth) :
    forest (LeafRound.survivors (AddressGraph.graph depth) R) h n =
      (forest R h (n + 3)).bind (step n) := by
  classical
  let S := LeafRound.survivors (AddressGraph.graph depth) R
  change forest S h n = (forest R h (n + 3)).bind (step n)
  by_cases hBefore : none ∈ R
  · have hSurvives : none ∈ S ↔ survivingRoot (slots R h (n + 3)) := by
      simpa only [hBefore, true_and] using survives_iff R h n (by omega)
    by_cases hAfter : none ∈ S
    · simp only [forest, hAfter, hBefore, ite_true]
      change some (slots S h n) = step n (slots R h (n + 3))
      rw [step, ite_eq_left (hSurvives.mp hAfter)]
      congr 1
      funext b
      by_cases hb : first h b ∈ R
      · have hC : first h b ∈ S ↔ eventC (shape R b (n + 3) (emptyPath h)) := by
          rw [LeafRound.child_survives_iff hAfter (active_first hb), ← parent_emptyPath b h]
          exact branchC_shape R b n _ (show 3 < depth by omega)
        unfold slots
        rw [branch_of_mem hb]
        by_cases hChild : first h b ∈ S
        · have hPathFit : (emptyPath h).val.length + (n + 3) < depth := by
            simpa [emptyPath] using hFit
          rw [branch_of_mem hChild, shape_survivors R b n (emptyPath h) hPathFit hChild]
          simp [updateChild, hC.mp hChild]
        · rw [branch_of_notMem hChild]
          simp [updateChild, hC.not.mp hChild]
      · have hb' : first h b ∉ S := fun hMem => hb hMem.1
        simp [slots, branch_of_notMem hb, branch_of_notMem hb']
    · simp [forest, hAfter, hBefore, step, hSurvives.not.mp hAfter]
  · have hAfter : none ∉ S := fun hMem => hBefore hMem.1
    simp [forest, hBefore, hAfter]

/-- Iterate the root process while dropping three levels of branch data per round. -/
noncomputable def iterate : (rounds n : ℕ) →
    Option (RootBranches (n + 3 * rounds)) → Option (RootBranches n)
  | 0, _, f => f
  | rounds + 1, n, f => iterate rounds n (f.bind (step (n + 3 * rounds)))

theorem iterate_remaining (seeds : Set (Address depth)) (h : 0 < depth) (rounds n start : ℕ)
    (hFit : n + 3 * rounds < depth) :
    iterate rounds n (forest (remaining (AddressGraph.graph depth) seeds start) h (n + 3 * rounds)) =
      forest (remaining (AddressGraph.graph depth) seeds (start + rounds)) h n := by
  induction rounds generalizing start with
  | zero => rfl
  | succ rounds ih =>
    rw [iterate]
    change iterate rounds n ((forest (remaining (AddressGraph.graph depth) seeds start) h
      (n + 3 * rounds + 3)).bind (step (n + 3 * rounds))) = _
    rw [← forest_survivors _ h (n + 3 * rounds) (by omega : n + 3 * rounds + 3 < depth)]
    rw [← LeafRound.remaining_succ, ih (start + 1) (by omega)]
    rw [show start + 1 + rounds = start + (rounds + 1) by omega]

end CubicLeafRule.AddressRoot
