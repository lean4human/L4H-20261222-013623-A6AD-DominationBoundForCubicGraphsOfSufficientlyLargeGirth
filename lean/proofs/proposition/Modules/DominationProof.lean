import ForestLaw
import LeafRuleCost

namespace CubicLeafRule.DominationProof

open ReferenceTree AddressRoot BranchLaw WeightedBranches RootSupport RootLaw DegreeLaw ForestLaw


variable {Ω β : Type}

open Classical in
private theorem eventRate_uniform [Fintype Ω] (P : Set Ω) :
    eventRate P = ∑ x, if x ∈ P then (1 : ℚ) / Nat.card Ω else 0 := by
  have hFilter : Finset.univ.filter (· ∈ P) = P.toFinset := by ext; simp
  rw [← Finset.sum_filter, hFilter]
  unfold eventRate
  rw [Set.ncard_eq_toFinset_card', Finset.sum_const, nsmul_eq_mul, mul_one_div]

open Classical in
private theorem presentEventRate [Fintype Ω] [Fintype β] (sample : Ω → Option β) (P : β → Prop) :
    eventRate {x | ∃ y, sample x = some y ∧ P y} =
      ∑ y, if P y then imageWeight sample (fun _ => (1 : ℚ) / Nat.card Ω) (some y) else 0 := by
  let ev (x : Option β) : Bool := x.elim false (fun y => decide (P y))
  have hEvent (x : Ω) : (∃ y, sample x = some y ∧ P y) ↔ ev (sample x) = true := by
    cases hs : sample x <;> simp [ev]
  rw [eventRate_uniform]
  calc
    _ = imageWeight (ev ∘ sample) (fun _ => (1 : ℚ) / Nat.card Ω) true := by
      unfold imageWeight
      apply Finset.sum_congr rfl
      intro x _
      simp only [Set.mem_ofPred_eq, hEvent, Function.comp_apply]
    _ = _ := by
      rw [imageWeight_comp, imageWeight, Fintype.sum_option]
      simp [ev]

private theorem selecting_pack {n : ℕ} (K : Finset (Fin 3)) (f : K → BranchLaw.Tree (n + 1)) :
    selectingRoot (pack K f) ↔ ¬ (0 < Fintype.card K ∧ ∀ i, eventA (f i)) := by
  have hPresent : (∃ i, (pack K f i).isSome) ↔ 0 < Fintype.card K := by
    simp only [Fintype.card_coe, Finset.card_pos, Finset.Nonempty, ← mem_support, support_pack]
  have hBranches : (∀ i t, pack K f i = some t → eventA t) ↔ ∀ i, eventA (f i) := by
    constructor
    · intro h i
      exact h i.val (f i) (scatter_mem K _ i.val i.property)
    · intro h i t ht
      classical
      by_cases hi : i ∈ K
      · simp [pack, scatter, hi] at ht
        exact ht ▸ h ⟨i, hi⟩
      · simp [pack, scatter, hi] at ht
  rw [selectingRoot, hPresent, hBranches]

open Classical in
private theorem sum_root_event (s : Weights) (n : ℕ) (m : Finset (Fin 3) → ℚ)
    (P : RootBranches n → Prop) :
    (∑ out, if P out then m (support out) * shapeMass s n out else 0) =
      ∑ K, m K * ∑ f : K → BranchLaw.Tree n, restrictWeight (fun f => P (pack K f))
        (fun f => ∏ i, treeWeight s n (f i)) f := by
  let weight (out : RootBranches n) : ℚ := if P out then m (support out) * shapeMass s n out else 0
  change (∑ out, weight out) = _
  rw [← (indexedForest n).sum_comp weight, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro K _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  change weight (pack K f) = _
  simp [weight, restrictWeight, shapeMass_pack, mul_ite]

open Classical in
private theorem selectedMass (s : Weights) (n : ℕ) (m : Finset (Fin 3) → ℚ) :
    (∑ out : RootBranches (n + 1), if selectingRoot out then m (support out) * shapeMass s (n + 1) out
      else 0) = ∑ j : Fin 4, degreeWeight m j.val * selectionMass s n j.val := by
  rw [sum_root_event s (n + 1) m selectingRoot, ← sum_by_degree m (fun j => selectionMass s n j)]
  apply Finset.sum_congr rfl
  intro K _
  congr 1
  have hTerm (f : K → BranchLaw.Tree (n + 1)) :
      restrictWeight (fun f => selectingRoot (pack K f)) (fun f => ∏ i, treeWeight s (n + 1) (f i)) f =
        restrictWeight (fun f => ¬ (0 < Fintype.card K ∧ ∀ i, eventA (f i)))
          (fun f => ∏ i, treeWeight s (n + 1) (f i)) f := by
    simp only [restrictWeight, selecting_pack]
  simp_rw [hTerm]
  change selectionMassOn s n K = _
  rw [selectionMassOn_eq, selectionMass_eq, Fintype.card_coe]

private theorem totalPresentMass (s : Weights) (n : ℕ) (m : Finset (Fin 3) → ℚ) :
    (∑ out : RootBranches n, m (support out) * shapeMass s n out) = ∑ j : Fin 4, degreeWeight m j.val := by
  have h := sum_root_event s n m (fun _ => True)
  simp only [ite_true, restrictWeight] at h
  rw [h]
  simp_rw [← shapeMass_pack, shapeMass_normalized, mul_one]
  simpa using sum_by_degree m (fun _ => 1)

private theorem chosen_event (f : Address 62 → Fin 16) (r n : ℕ) :
    none ∈ chosen (AddressGraph.graph 62) (remaining (AddressGraph.graph 62)
      (f ⁻¹' ({0} : Set (Fin 16))) r) ↔
      ∃ out, actualForest (by decide : 0 < 62) r (n + 1) f = some out ∧ selectingRoot out := by
  classical
  let R := remaining (AddressGraph.graph 62) (f ⁻¹' ({0} : Set (Fin 16))) r
  change none ∈ chosen (AddressGraph.graph 62) R ↔
    ∃ out, forest R (by decide : 0 < 62) (n + 1) = some out ∧ selectingRoot out
  by_cases h : none ∈ R
  · rw [chosen_iff R (by decide) n (by decide) h]
    simp [forest, h]
  · have hNot : none ∉ chosen (AddressGraph.graph 62) R := fun hc => h hc.1
    simp [hNot, forest, h]

theorem exact_address_round_rate (r : ℕ) (hr : r < 20) :
    roundRate (AddressGraph.graph 62) none ({0} : Set (Fin 16)) r =
      (LeafCost.ExactState.run (r + 1)).cost - (LeafCost.ExactState.run r).cost := by
  classical
  let n := 59 - 3 * r
  have hFit : n + 1 + 3 * r + 2 = 62 := by omega
  unfold roundRate
  have hEvents : {f : Address 62 → Fin 16 | none ∈ chosen (AddressGraph.graph 62)
      (remaining (AddressGraph.graph 62) (f ⁻¹' ({0} : Set (Fin 16))) r)} =
      {f | ∃ out, actualForest (by decide : 0 < 62) r (n + 1) f = some out ∧ selectingRoot out} :=
    Set.ext (fun f => chosen_event f r n)
  rw [hEvents, presentEventRate]
  change (∑ out, if selectingRoot out then
    imageWeight (actualForest (by decide : 0 < 62) r (n + 1)) (uniformWeight 62) (some out) else 0) = _
  simp_rw [actualForest_mass _ r (n + 1) hFit]
  rw [selectedMass]
  obtain ⟨h0, h1, h2, h3⟩ := exact_degreeWeights r
  simp only [Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty, Fin.val_zero, Fin.val_succ,
    h0, h1, h2, h3, add_zero]
  rw [exact_round_cost r n]
  ring

theorem exact_address_final_rate :
    survivorRate (AddressGraph.graph 62) none ({0} : Set (Fin 16)) 20 =
      let s := LeafCost.ExactState.run 20; s.x0 + s.x1 + s.x2 + s.x3 := by
  classical
  have hEvents : {f : Address 62 → Fin 16 | none ∈ remaining (AddressGraph.graph 62)
      (f ⁻¹' ({0} : Set (Fin 16))) 20} =
      {f | ∃ out, actualForest (by decide : 0 < 62) 20 0 f = some out ∧ True} := by
    ext f
    simp [actualForest, forest]
  rw [survivorRate, hEvents, presentEventRate]
  simp only [ite_true]
  change (∑ out, imageWeight (actualForest (by decide : 0 < 62) 20 0) (uniformWeight 62) (some out)) = _
  simp_rw [actualForest_mass (depth := 62) (by decide) 20 0 (by decide)]
  rw [totalPresentMass]
  obtain ⟨h0, h1, h2, h3⟩ := exact_degreeWeights 20
  simp only [Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty, Fin.val_zero, Fin.val_succ,
    h0, h1, h2, h3, add_zero]
  ring

theorem domination_bound : cubicDominationStatement := by
  apply AddressGraph.target_of_address_rate (show 61 ≤ 62 by decide)
  rw [outputRate_of_roundRates _ _ _ exact_address_round_rate exact_address_final_rate]
  exact LeafCost.exact_twenty_round_bound.le

end CubicLeafRule.DominationProof
