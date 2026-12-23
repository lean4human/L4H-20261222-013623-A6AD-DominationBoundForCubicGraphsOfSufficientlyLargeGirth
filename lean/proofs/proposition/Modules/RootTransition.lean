import RootSupport
import RootLaw

namespace CubicLeafRule.RootTransition

open AddressRoot BranchLaw WeightedBranches RootSupport RootLaw


private theorem surviving_pack {n : ℕ} (K : Finset (Fin 3)) (f : K → BranchLaw.Tree (n + 3)) :
    survivingRoot (pack K f) ↔ 2 ≤ K.card ∧ ∀ i, eventB (f i) := by
  unfold survivingRoot
  rw [twoPresent_iff, support_pack]
  constructor
  · rintro ⟨hDeg, hBranch⟩
    exact ⟨hDeg, fun i => hBranch i.val (f i) (scatter_mem K _ i.val i.property)⟩
  · rintro ⟨hDeg, hBranch⟩
    refine ⟨hDeg, fun i t he => ?_⟩
    classical
    by_cases hi : i ∈ K
    · simp [pack, scatter, hi] at he
      exact he ▸ hBranch ⟨i, hi⟩
    · simp [pack, scatter, hi] at he

open Classical in
private theorem step_pack (n : ℕ) (K : Finset (Fin 3)) (f : K → BranchLaw.Tree (n + 3)) :
    step n (pack K f) = if 2 ≤ K.card ∧ ∀ i, eventB (f i) then
      some (scatter K (fun i => updateChild n (f i))) else none := by
  unfold step
  by_cases h : 2 ≤ K.card ∧ ∀ i, eventB (f i)
  · rw [ite_eq_left ((surviving_pack K f).mpr h), ite_eq_left h]
    congr 1
    funext i
    by_cases hi : i ∈ K <;> simp [pack, scatter, hi]
  · rw [ite_eq_right ((surviving_pack K f).not.mpr h), ite_eq_right h]

private theorem scatter_eq_iff {n : ℕ} (K : Finset (Fin 3)) (f : K → Option (BranchLaw.Tree n))
    (out : RootBranches n) : scatter K f = out ↔ support out ⊆ K ∧ ∀ i : K, f i = out i.val := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · by_contra hNot
      have hNone := (congrFun h i).symm.trans (scatter_not_mem K f i hNot)
      simp [hNone] at hi
    · exact (scatter_mem K f i.val i.property).symm.trans (congrFun h i)
  · rintro ⟨h, hs⟩
    rw [funext hs, scatter_restrict K out h]

open Classical in
/-- The mass of a fixed new support and fixed retained trees, given the old support `K`.
The old root must have degree at least two. All new positions must be among the old ones. -/
noncomputable def supportStep (s : Weights) (K J : Finset (Fin 3)) : ℚ :=
  if 2 ≤ K.card ∧ J ⊆ K then s.c ^ J.card * s.d ^ (K.card - J.card) else 0

private theorem root_slot_product (s : Weights) (n : ℕ) (K : Finset (Fin 3)) (out : RootBranches n)
    (h : support out ⊆ K) :
    (∏ i : K, updatedChildWeight s n (out i.val)) =
      s.c ^ (support out).card * s.d ^ (K.card - (support out).card) * shapeMass s.next n out := by
  rw [Finset.prod_coe_sort (s := K) (f := fun i => updatedChildWeight s n (out i)),
    ← Finset.prod_sdiff h]
  have hDrop : (∏ i ∈ K \ support out, updatedChildWeight s n (out i)) =
      s.d ^ (K.card - (support out).card) := by
    rw [← Finset.card_sdiff_of_subset h, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    rw [none_of_not_mem out (Finset.mem_sdiff.mp hi).2]
    rfl
  have hKeep : (∏ i ∈ support out, updatedChildWeight s n (out i)) =
      s.c ^ (support out).card * shapeMass s.next n out := by
    rw [← Finset.prod_coe_sort (s := support out) (f := fun i => updatedChildWeight s n (out i))]
    have hTerm (i : support out) : updatedChildWeight s n (out i.val) =
        s.c * treeWeight s.next n (childAt out i) := by
      rw [← some_childAt out i]
      rfl
    simp_rw [hTerm]
    simp [Finset.prod_mul_distrib, shapeMass]
  rw [hDrop, hKeep]
  ring

private theorem step_contribution_of_subset (s : Weights) (n : ℕ) (K : Finset (Fin 3))
    (out : RootBranches n) (hDeg : 2 ≤ K.card) (hSubset : support out ⊆ K) :
    imageWeight (fun f : K → BranchLaw.Tree (n + 3) => step n (pack K f))
      (fun f => ∏ i, treeWeight s (n + 3) (f i)) (some out) =
      imageWeight (fun (f : K → BranchLaw.Tree (n + 3)) i => updateChild n (f i))
        (eligibleWeight s n) (fun i => out i.val) := by
  classical
  unfold imageWeight eligibleWeight
  apply Finset.sum_congr rfl
  intro f _
  dsimp only
  simp only [restrictWeight, Fintype.prod_ite_zero]
  by_cases hB : ∀ i, eventB (f i)
  · have hStep : step n (pack K f) = some out ↔
        (fun i => updateChild n (f i)) = (fun i : K => out i.val) := by
      rw [step_pack, ite_eq_left ⟨hDeg, hB⟩, Option.some.injEq, scatter_eq_iff, and_iff_right hSubset,
        funext_iff]
    by_cases hOut : (fun i => updateChild n (f i)) = fun i : K => out i.val
    · rw [ite_eq_left (hStep.mpr hOut), ite_eq_left hOut, ite_eq_left hB]
    · rw [ite_eq_right (hStep.not.mpr hOut), ite_eq_right hOut]
  · have hStep : step n (pack K f) = none := by
      rw [step_pack, ite_eq_right (fun h => hB h.2)]
    have hNo : step n (pack K f) ≠ some out := by simp [hStep]
    rw [ite_eq_right hNo, ite_eq_right hB]
    split <;> rfl

theorem step_contribution (s : Weights) (n : ℕ) (K : Finset (Fin 3)) (out : RootBranches n) :
    imageWeight (fun f : K → BranchLaw.Tree (n + 3) => step n (pack K f))
      (fun f => ∏ i, treeWeight s (n + 3) (f i)) (some out) =
      supportStep s K (support out) * shapeMass s.next n out := by
  classical
  by_cases h : 2 ≤ K.card ∧ support out ⊆ K
  · rw [step_contribution_of_subset s n K out h.1 h.2, surviving_branches,
      root_slot_product s n K out h.2, supportStep, ite_eq_left h]
  · rw [supportStep, ite_eq_right h, zero_mul]
    unfold imageWeight
    apply Finset.sum_eq_zero
    intro f _
    have hNo : step n (pack K f) ≠ some out := by
      rw [step_pack]
      by_cases hB : 2 ≤ K.card ∧ ∀ i, eventB (f i)
      · rw [ite_eq_left hB]
        intro he
        exact h ⟨hB.1, ((scatter_eq_iff _ _ _).mp (Option.some.inj he)).1⟩
      · rw [ite_eq_right hB]
        intro he
        contradiction
    exact ite_eq_right hNo

noncomputable def nextSupportWeights (s : Weights) (m : Finset (Fin 3) → ℚ) (J : Finset (Fin 3)) : ℚ :=
  ∑ K, m K * supportStep s K J

/-- The joint law stays factored by support. Weights arriving at a new support are added
over the old supports, while the surviving shapes use the common updated branch law. -/
theorem step_preserves {Ω : Type} [Fintype Ω] (s : Weights) (n : ℕ)
    (sample : Ω → Option (RootBranches (n + 3))) (m : Ω → ℚ)
    (rootWeights : Finset (Fin 3) → ℚ)
    (hMass : ∀ old, imageWeight sample m (some old) =
      rootWeights (support old) * shapeMass s (n + 3) old)
    (out : RootBranches n) :
    imageWeight (fun x => (sample x).bind (step n)) m (some out) =
      nextSupportWeights s rootWeights (support out) * shapeMass s.next n out := by
  classical
  let contribution (old : RootBranches (n + 3)) : ℚ :=
    if step n old = some out then rootWeights (support old) * shapeMass s (n + 3) old else 0
  have hPresent : imageWeight (fun x => x.bind (step n)) (imageWeight sample m) (some out) =
      ∑ old, contribution old := by
    rw [imageWeight, Fintype.sum_option]
    simp [Option.bind, contribution, hMass]
  change imageWeight ((fun x => x.bind (step n)) ∘ sample) m (some out) = _
  rw [imageWeight_comp, hPresent, ← (indexedForest (n + 3)).sum_comp contribution, Fintype.sum_sigma]
  unfold nextSupportWeights
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro K _
  change (∑ f : K → BranchLaw.Tree (n + 3), contribution (pack K f)) = _
  rw [mul_assoc, ← step_contribution s n K out, imageWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  unfold contribution
  simp only [support_pack, shapeMass_pack]
  by_cases hStep : step n (pack K f) = some out <;> simp [hStep]

end CubicLeafRule.RootTransition
