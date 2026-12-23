import BranchLaw

namespace CubicLeafRule.SeedLaw

open BranchLaw WeightedBranches


variable {α β : Type}

/-- Labels strictly below the top of the branch. A `true` label seeds its vertex. -/
def DescendantLabels : ℕ → Type
  | 0 => Unit
  | n + 1 => (Bool × Bool) × (DescendantLabels n × DescendantLabels n)

instance labelFintype : (n : ℕ) → Fintype (DescendantLabels n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI := labelFintype n
    inferInstanceAs (Fintype ((Bool × Bool) × (DescendantLabels n × DescendantLabels n)))

def labelWeight (r : ℚ) : Bool → ℚ
  | false => r
  | true => 1 - r

def pairWeight (r : ℚ) (labels : Bool × Bool) : ℚ :=
  labelWeight r labels.1 * labelWeight r labels.2

def labelsWeight (r : ℚ) : (n : ℕ) → DescendantLabels n → ℚ
  | 0, _ => 1
  | n + 1, (labels, left, right) =>
    pairWeight r labels * (labelsWeight r n left * labelsWeight r n right)

private theorem two_sums [Fintype α] (m : α → ℚ) :
    (∑ p : α × α, m p.1 * m p.2) = (∑ p, m p) * ∑ p, m p := by
  rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum]

theorem labelsWeight_normalized (r : ℚ) (n : ℕ) : ∑ x, labelsWeight r n x = 1 := by
  induction n with
  | zero => change (∑ _ : Unit, (1 : ℚ)) = 1; simp
  | succ n ih =>
    change (∑ x : (Bool × Bool) × (DescendantLabels n × DescendantLabels n),
      pairWeight r x.1 * (labelsWeight r n x.2.1 * labelsWeight r n x.2.2)) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, two_sums, ih]
    simp only [pairWeight, mul_one]
    rw [two_sums]
    simp [labelWeight]

def initialWeights (r : ℚ) : Weights :=
  let t := r * r
  ⟨2 * t * (1 - t), t * t⟩

/-- With the top and its parent both unseeded, the top survives exactly when its two child
labels are false. If it survives, the same condition can be checked independently below
each child, whose own label and parent's label are now known. -/
def initialBranch : (n : ℕ) → DescendantLabels (n + 1) → Option (BranchLaw.Tree n)
  | 0, (labels, _) => if labels.1 = false ∧ labels.2 = false then some () else none
  | n + 1, (labels, left, right) =>
    if labels.1 = false ∧ labels.2 = false then
      some (keepPair (initialBranch n left) (initialBranch n right))
    else none

private theorem gate_weight [Fintype α] (r : ℚ) (m : α → ℚ) (f : α → β) (out : Option β) :
    imageWeight (fun x : (Bool × Bool) × α =>
      if x.1.1 = false ∧ x.1.2 = false then some (f x.2) else none)
        (fun x => pairWeight r x.1 * m x.2) out =
      match out with
      | none => (1 - r * r) * ∑ x, m x
      | some y => r * r * imageWeight f m y := by
  classical
  cases out with
  | none =>
    simp [imageWeight, Fintype.sum_prod_type, pairWeight, labelWeight,
      ← Finset.mul_sum]
    ring
  | some y =>
    simp [imageWeight, Fintype.sum_prod_type, pairWeight, labelWeight,
      Finset.mul_sum, mul_ite]

private theorem unit_image [Fintype α] (m : α → ℚ) (u : Unit) :
    imageWeight (fun _ => ()) m u = ∑ x, m x := by
  cases u
  simp [imageWeight]

/-- The initial branch survives with mass `r^2` given unseeded labels at its top and parent. Conditional on
that survival, its finite ordered shape has the independent offspring weights `initialWeights`. -/
theorem initialBranch_law (r : ℚ) (n : ℕ) (out : Option (BranchLaw.Tree n)) :
    imageWeight (initialBranch n) (labelsWeight r (n + 1)) out =
      match out with
      | none => 1 - r * r
      | some t => r * r * treeWeight (initialWeights r) n t := by
  classical
  induction n with
  | zero =>
    change imageWeight (fun x : (Bool × Bool) × (Unit × Unit) =>
      if x.1.1 = false ∧ x.1.2 = false then some () else none)
      (fun x => pairWeight r x.1 * ((1 : ℚ) * 1)) out = _
    rw [gate_weight r (fun _ : Unit × Unit => (1 : ℚ) * 1) (fun _ => ()) out]
    cases out with
    | none => simp
    | some u =>
      change r * r * imageWeight (fun _ : Unit × Unit => ()) (fun _ => (1 : ℚ) * 1)
        (show Unit from u) = r * r * 1
      rw [unit_image]
      simp
  | succ n ih =>
    let mapPair (x : DescendantLabels (n + 1) × DescendantLabels (n + 1)) :=
      (initialBranch n x.1, initialBranch n x.2)
    let collect (p : Option (BranchLaw.Tree n) × Option (BranchLaw.Tree n)) : BranchLaw.Tree (n + 1) := keepPair p.1 p.2
    let m := labelsWeight r (n + 1)
    let productWeight (x : DescendantLabels (n + 1) × DescendantLabels (n + 1)) := m x.1 * m x.2
    change imageWeight (fun x : (Bool × Bool) × (DescendantLabels (n + 1) × DescendantLabels (n + 1)) =>
      if x.1.1 = false ∧ x.1.2 = false then some ((collect ∘ mapPair) x.2) else none)
        (fun x => pairWeight r x.1 * productWeight x.2) out = _
    rw [gate_weight r productWeight (collect ∘ mapPair) out]
    cases out with
    | none => simp [productWeight, two_sums, m, labelsWeight_normalized]
    | some t =>
      dsimp only
      rw [imageWeight_comp mapPair collect]
      have hProduct : imageWeight mapPair productWeight = fun p =>
          imageWeight (initialBranch n) m p.1 * imageWeight (initialBranch n) m p.2 :=
        funext (imageWeight_prod (initialBranch n) (initialBranch n) m m)
      rw [hProduct]
      change Offspring (BranchLaw.Tree n) at t
      change r * r * @imageWeight _ (Offspring (BranchLaw.Tree n)) _
        (fun p : Option (BranchLaw.Tree n) × Option (BranchLaw.Tree n) => keepPair p.1 p.2)
        (fun p => imageWeight (initialBranch n) m p.1 * imageWeight (initialBranch n) m p.2) t = _
      rw [imageWeight_keepPair]
      rcases t with _ | (x | ⟨x, y⟩) <;>
        simp only [m, ih, treeWeight, growWeight, initialWeights] <;> ring

theorem initialWeights_match : initialWeights (15 / 16) = exactWeights 0 := by
  norm_num [initialWeights, exactWeights, LeafCost.ExactState.run, LeafCost.ExactState.initial]

/-- A uniform label from `Fin 16` seeds its vertex exactly at label zero. -/
def seedStatus (a : Fin 16) : Bool := decide (a = 0)

theorem seedStatus_weight (b : Bool) :
    imageWeight seedStatus (fun _ => 1 / 16) b = labelWeight (15 / 16) b := by
  cases b <;> norm_num [imageWeight, seedStatus, labelWeight, Fin.sum_univ_succ]

/-- Replacing the graph's independent uniform labels by seed flags gives exactly the
independent weights used by the finite branching computation. -/
theorem seedStatus_independent {ι : Type} [Fintype ι] [DecidableEq ι] (out : ι → Bool) :
    imageWeight (fun (labels : ι → Fin 16) i => seedStatus (labels i))
      (fun _ => (1 : ℚ) / Nat.card (ι → Fin 16)) out = ∏ i, labelWeight (15 / 16) (out i) := by
  have hUniform : (fun _ : ι → Fin 16 => (1 : ℚ) / Nat.card (ι → Fin 16)) =
      fun _ => ∏ _ : ι, (1 / 16 : ℚ) := by
    funext _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Finset.prod_const,
      Finset.card_univ, div_pow, one_pow, Nat.cast_pow]
    norm_num
  rw [hUniform, imageWeight_coordinates (fun _ => seedStatus) (fun _ _ => 1 / 16) out]
  simp only [seedStatus_weight]

end CubicLeafRule.SeedLaw
