import BranchLaw
import Mathlib.Data.Finset.Powerset

namespace CubicLeafRule.RootLaw

open BranchLaw WeightedBranches


variable {ι α : Type}

private theorem sum_restrict_all [Fintype ι] [DecidableEq ι] [Fintype α] (P : ι → α → Prop)
    (m : ι → α → ℚ) :
    (∑ x : ι → α, restrictWeight (fun x => ∀ i, P i (x i)) (fun x => ∏ i, m i (x i)) x) =
      ∏ i, ∑ a, restrictWeight (P i) (m i) a := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [restrictWeight, Fintype.prod_ite_zero]

private theorem sum_restrict_compl [Fintype α] (P : α → Prop) (m : α → ℚ) :
    (∑ x, restrictWeight (fun x => ¬ P x) m x) =
      (∑ x, m x) - ∑ x, restrictWeight P m x := by
  classical
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [restrictWeight, h]

/-- Selection mass conditional on independent active branches indexed by `ι`.
An isolated root is selected, as is a root with a leaf neighbor. -/
noncomputable def selectionMassOn (s : Weights) (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] : ℚ :=
  ∑ x : ι → BranchLaw.Tree (n + 1), restrictWeight
    (fun x => ¬ (0 < Fintype.card ι ∧ ∀ i, eventA (x i))) (fun x => ∏ i, treeWeight s (n + 1) (x i)) x

theorem selectionMassOn_eq (s : Weights) (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    selectionMassOn s n ι = if Fintype.card ι = 0 then 1 else 1 - s.a ^ Fintype.card ι := by
  classical
  unfold selectionMassOn
  rw [sum_restrict_compl, ← Fintype.prod_sum]
  simp only [treeWeight_normalized, Finset.prod_const_one]
  by_cases h : Fintype.card ι = 0
  · simp [h, restrictWeight]
  · have hk := Nat.pos_of_ne_zero h
    simp only [h, ite_false, hk, true_and]
    rw [sum_restrict_all]
    simp [eventA_mass]

noncomputable def selectionMass (s : Weights) (n k : ℕ) : ℚ := selectionMassOn s n (Fin k)

theorem selectionMass_eq (s : Weights) (n k : ℕ) :
    selectionMass s n k = if k = 0 then 1 else 1 - s.a ^ k := by
  simpa only [selectionMass, Fintype.card_fin] using selectionMassOn_eq s n (Fin k)

noncomputable def eligibleWeight [Fintype ι] (s : Weights) (n : ℕ)
    (x : ι → BranchLaw.Tree (n + 3)) : ℚ :=
  ∏ i, restrictWeight eventB (treeWeight s (n + 3)) (x i)

def updatedChildWeight (s : Weights) (n : ℕ) : Option (BranchLaw.Tree n) → ℚ
  | none => s.d
  | some t => s.c * treeWeight s.next n t

/-- Once the old degree is at least two, all active branches must satisfy `B` for the root
to survive. The joint mass of the resulting branches factors by their old positions. -/
theorem surviving_branches [Fintype ι] [DecidableEq ι] (s : Weights) (n : ℕ)
    (out : ι → Option (BranchLaw.Tree n)) :
    imageWeight (fun (x : ι → BranchLaw.Tree (n + 3)) i => updateChild n (x i)) (eligibleWeight s n) out =
      ∏ i, updatedChildWeight s n (out i) := by
  unfold eligibleWeight
  rw [imageWeight_coordinates]
  apply Finset.prod_congr rfl
  intro i _
  cases h : out i with
  | none => exact updateChild_none s n
  | some t => exact updateChild_some s n t

open Classical in
private noncomputable def retained [Fintype ι] (n : ℕ) (x : ι → BranchLaw.Tree (n + 3)) : Finset ι :=
  Finset.univ.filter (fun i => eventC (x i))

private theorem retained_eq_iff [Fintype ι] (n : ℕ) (x : ι → BranchLaw.Tree (n + 3)) (K : Finset ι) :
    retained n x = K ↔ ∀ i, eventC (x i) ↔ i ∈ K := by
  rw [Finset.ext_iff]
  simp [retained]

private theorem child_retained_mass (s : Weights) (n : ℕ) :
    (∑ x, restrictWeight eventC (restrictWeight eventB (treeWeight s (n + 3))) x) = s.c := by
  rw [← eventC_mass s n]
  apply Finset.sum_congr rfl
  intro x _
  classical
  by_cases h : eventC x
  · simp [restrictWeight, h, eventC_implies_eventB h]
  · simp [restrictWeight, h]

theorem retention_pattern_mass [Fintype ι] [DecidableEq ι] (s : Weights) (n : ℕ) (K : Finset ι) :
    imageWeight (retained n) (eligibleWeight s n) K =
      s.c ^ K.card * s.d ^ (Fintype.card ι - K.card) := by
  classical
  have hRewrite : imageWeight (retained n) (eligibleWeight s n) K =
      ∑ x : ι → BranchLaw.Tree (n + 3), restrictWeight (fun x => ∀ i, eventC (x i) ↔ i ∈ K)
        (fun x => ∏ i, restrictWeight eventB (treeWeight s (n + 3)) (x i)) x := by
    unfold imageWeight eligibleWeight restrictWeight
    apply Finset.sum_congr rfl
    intro x _
    simp only [retained_eq_iff]
  rw [hRewrite, sum_restrict_all (fun (i : ι) (x : BranchLaw.Tree (n + 3)) => eventC x ↔ i ∈ K)
    (fun _ => restrictWeight eventB (treeWeight s (n + 3)))]
  have hMass (i : ι) :
      (∑ x : BranchLaw.Tree (n + 3), restrictWeight (fun x => eventC x ↔ i ∈ K)
        (restrictWeight eventB (treeWeight s (n + 3))) x) = if i ∈ K then s.c else s.d := by
    by_cases hi : i ∈ K
    · simpa only [hi, iff_true, ite_true] using child_retained_mass s n
    · simp only [hi, iff_false, ite_false]
      rw [sum_restrict_compl, eventB_mass s (n + 1), child_retained_mass, Weights.d]
  simp_rw [hMass]
  rw [Finset.prod_ite]
  have hKeep : Finset.univ.filter (· ∈ K) = K := by ext i; simp
  have hDrop : Finset.univ.filter (· ∉ K) = Kᶜ := by ext i; simp
  rw [hKeep, hDrop]
  rw [Finset.prod_const, Finset.prod_const, Finset.card_compl]

/-- The mass arriving at new root degree `j` from old degree `k`, including the requirement
that a surviving root had at least two active neighbors. -/
noncomputable def survivalMass (s : Weights) (n k j : ℕ) : ℚ :=
  if 2 ≤ k then
    imageWeight (Finset.card ∘ retained n) (eligibleWeight s n : (Fin k → _) → ℚ) j
  else 0

theorem survivalMass_eq (s : Weights) (n k j : ℕ) :
    survivalMass s n k j = if 2 ≤ k then (Nat.choose k j : ℚ) * s.c ^ j * s.d ^ (k - j) else 0 := by
  classical
  unfold survivalMass
  by_cases hk : 2 ≤ k
  · simp only [hk, ite_true]
    rw [imageWeight_comp, imageWeight]
    simp_rw [retention_pattern_mass, Fintype.card_fin]
    simp only [← Finset.sum_filter]
    have hSets : (Finset.univ : Finset (Finset (Fin k))).filter (fun K => K.card = j) =
        (Finset.univ : Finset (Fin k)).powersetCard j := by
      ext K
      simp [Finset.mem_powersetCard]
    rw [hSets]
    rw [Finset.sum_congr rfl (fun K h => by
      have hCard := (Finset.mem_powersetCard.mp h).2
      rw [hCard])]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    ring
  · simp [hk]

/-- The exact recurrence adds the selection mass from each possible old root degree. -/
theorem exact_round_cost (r n : ℕ) :
    let x := LeafCost.ExactState.run r
    let s := exactWeights r
    (LeafCost.ExactState.run (r + 1)).cost = x.cost +
      x.x0 * selectionMass s n 0 + x.x1 * selectionMass s n 1 +
      x.x2 * selectionMass s n 2 + x.x3 * selectionMass s n 3 := by
  have h := LeafCost.run_subtractions_nonneg r
  simp only [selectionMass_eq, exactWeights, Weights.a, LeafCost.ExactState.run,
    LeafCost.ExactState.step, max_eq_right h.2.1, max_eq_right h.2.2.1, max_eq_right h.2.2.2]
  norm_num
  ring

/-- Summing over old degrees two and three yields the four new root-degree weights in the
exact certificate. The branch depth can be any depth that records the three levels of a round. -/
theorem exact_root_degrees (r n : ℕ) :
    let x := LeafCost.ExactState.run r
    let y := LeafCost.ExactState.run (r + 1)
    let s := exactWeights r
    let mass j := x.x2 * survivalMass s n 2 j + x.x3 * survivalMass s n 3 j
    y.x0 = mass 0 ∧ y.x1 = mass 1 ∧ y.x2 = mass 2 ∧ y.x3 = mass 3 := by
  have h := (LeafCost.run_subtractions_nonneg r).1
  simp only [survivalMass_eq, exactWeights, Weights.d, Weights.c, Weights.b, Weights.a,
    LeafCost.ExactState.run, LeafCost.ExactState.step, max_eq_right h]
  norm_num [Nat.choose]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end CubicLeafRule.RootLaw
