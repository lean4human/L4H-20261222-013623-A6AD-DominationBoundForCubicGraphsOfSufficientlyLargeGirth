import LabelLayout

namespace CubicLeafRule.InitialRootLaw

open ReferenceTree AddressGraph AddressSeed AddressRoot SeedLaw BranchLaw LabelLayout WeightedBranches


open Classical in
/-- Apply the seed rule after the flags have been split into root and branch coordinates. -/
noncomputable def layoutForest (n : ℕ) (x : Labels (n + 1)) : Option (RootBranches n) :=
  if x.1 = false ∧ ∀ b, (x.2 b).1 = false then
    some (fun b => initialBranch n (x.2 b).2)
  else none

theorem initialForest_layout (n : ℕ) (f : Address (n + 2) → Bool) :
    initialForest f n (by omega) = layoutForest n (treeLabels (n + 1) f) := by
  simp only [initialForest, layoutForest, treeLabels_root, treeLabels_top, treeLabels_below]

private theorem layoutForest_eq_some (n : ℕ) (x : Labels (n + 1)) (out : RootBranches n) :
    layoutForest n x = some out ↔
      x.1 = false ∧ ∀ b, (x.2 b).1 = false ∧ initialBranch n (x.2 b).2 = out b := by
  classical
  unfold layoutForest
  by_cases hx : x.1 = false ∧ ∀ b, (x.2 b).1 = false
  · rw [ite_eq_left hx]
    constructor
    · intro he
      exact ⟨hx.1, fun b => ⟨hx.2 b, congrFun (Option.some.inj he) b⟩⟩
    · intro he
      exact congrArg some (funext fun b => (he.2 b).2)
  · rw [ite_eq_right hx]
    constructor
    · intro h
      contradiction
    · intro h
      exact (hx ⟨h.1, fun b => (h.2 b).1⟩).elim

def initialSlotWeight (r : ℚ) (n : ℕ) : Option (BranchLaw.Tree n) → ℚ
  | none => 1 - r * r
  | some t => r * r * treeWeight (initialWeights r) n t

private theorem layoutForest_gate (r : ℚ) (n : ℕ) (out : RootBranches n) :
    imageWeight (layoutForest n) (layoutWeight r (n + 1)) (some out) =
      r * imageWeight (fun (x : Fin 3 → Bool × DescendantLabels (n + 1)) b =>
          ((x b).1, initialBranch n (x b).2))
        (fun x => ∏ b, labelWeight r (x b).1 * labelsWeight r (n + 1) (x b).2)
        (fun b => (false, out b)) := by
  classical
  simp [imageWeight, layoutWeight, layoutForest_eq_some, Fintype.sum_prod_type,
    labelWeight, Finset.mul_sum, mul_ite, funext_iff, Prod.mk.injEq]

private theorem layout_slot_weight (r : ℚ) (n : ℕ) (t : Option (BranchLaw.Tree n)) :
    imageWeight (fun x : Bool × DescendantLabels (n + 1) => (x.1, initialBranch n x.2))
      (fun x => labelWeight r x.1 * labelsWeight r (n + 1) x.2) (false, t) =
      r * initialSlotWeight r n t := by
  change imageWeight (fun x : Bool × DescendantLabels (n + 1) => (id x.1, initialBranch n x.2))
    _ _ = _
  rw [imageWeight_prod, initialBranch_law]
  cases t <;> simp [imageWeight, initialSlotWeight, labelWeight]

theorem layoutForest_mass (r : ℚ) (n : ℕ) (out : RootBranches n) :
    imageWeight (layoutForest n) (layoutWeight r (n + 1)) (some out) =
      r ^ 4 * ∏ b, initialSlotWeight r n (out b) := by
  classical
  rw [layoutForest_gate]
  rw [imageWeight_coordinates (fun (_ : Fin 3) (x : Bool × DescendantLabels (n + 1)) =>
    (x.1, initialBranch n x.2)) (fun _ x => labelWeight r x.1 * labelsWeight r (n + 1) x.2)
    (fun b => (false, out b))]
  simp only [layout_slot_weight, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

/-- The law on every particular present ordered initial forest, before grouping by degree. -/
theorem initialForest_mass (r : ℚ) (n : ℕ) (out : RootBranches n) :
    imageWeight (fun f : Address (n + 2) → Bool => initialForest f n (by omega))
      (fun f => ∏ v, labelWeight r (f v)) (some out) =
      r ^ 4 * ∏ b, initialSlotWeight r n (out b) := by
  classical
  calc
    _ = imageWeight (layoutForest n ∘ treeLabels (n + 1))
        (layoutWeight r (n + 1) ∘ treeLabels (n + 1)) (some out) := by
      unfold imageWeight
      apply Finset.sum_congr rfl
      intro f _
      simp only [Function.comp_apply, tree_label_weight r (n + 1) f]
      have hf := initialForest_layout n f
      by_cases h : layoutForest n (treeLabels (n + 1) f) = some out
      · rw [ite_eq_left (hf.trans h), ite_eq_left h]
      · rw [ite_eq_right (fun he => h (hf.symm.trans he)), ite_eq_right h]
    _ = imageWeight (layoutForest n) (layoutWeight r (n + 1)) (some out) := by
      unfold imageWeight
      exact (treeLabels (n + 1)).sum_comp (fun x =>
        @ite ℚ (layoutForest n x = some out) (Classical.propDecidable _) (layoutWeight r (n + 1) x) 0)
    _ = _ := layoutForest_mass r n out

/-- The same joint law using the uniform `Fin 16` labels of the actual domination rule. -/
theorem initialForest_mass_uniform (n : ℕ) (out : RootBranches n) :
    imageWeight (fun f : Address (n + 2) → Fin 16 => initialForest (seedStatus ∘ f) n (by omega))
      (fun _ => (1 : ℚ) / Nat.card (Address (n + 2) → Fin 16)) (some out) =
      (15 / 16 : ℚ) ^ 4 * ∏ b, initialSlotWeight (15 / 16) n (out b) := by
  classical
  change imageWeight ((fun f : Address (n + 2) → Bool => initialForest f n (by omega)) ∘
      fun f : Address (n + 2) → Fin 16 => seedStatus ∘ f) _ _ = _
  rw [imageWeight_comp]
  have hWeight : imageWeight (fun f : Address (n + 2) → Fin 16 => seedStatus ∘ f)
      (fun _ => (1 : ℚ) / Nat.card (Address (n + 2) → Fin 16)) =
        fun f => ∏ v, labelWeight (15 / 16) (f v) :=
    funext seedStatus_independent
  rw [hWeight]
  exact initialForest_mass (15 / 16) n out

end CubicLeafRule.InitialRootLaw
