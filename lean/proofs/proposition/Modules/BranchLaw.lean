import WeightedBranches
import LeafCostSound

namespace CubicLeafRule.BranchLaw

open WeightedBranches

variable {α : Type}

/-- A rooted ordered binary tree recorded through a given depth. At the last level only the
presence of a vertex is recorded. -/
def Tree : ℕ → Type
  | 0 => Unit
  | n + 1 => Offspring (Tree n)

instance treeFintype : (n : ℕ) → Fintype (Tree n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI := treeFintype n
    inferInstanceAs (Fintype (Offspring (Tree n)))

structure Weights where
  q : ℚ
  w : ℚ

namespace Weights

def a (s : Weights) : ℚ := s.q + s.w
def b (s : Weights) : ℚ := s.q * s.a + s.w * s.a * s.a
def c (s : Weights) : ℚ := s.q * s.b + s.w * s.b * s.b
def d (s : Weights) : ℚ := s.b - s.c

def next (s : Weights) : Weights := ⟨s.q + 2 * s.w * s.d, s.w * s.c⟩

end Weights

def treeWeight (s : Weights) : (n : ℕ) → Tree n → ℚ
  | 0, _ => 1
  | n + 1, t => growWeight (1 - s.q - s.w) s.q s.w (treeWeight s n) t

def everyChild (P : α → Prop) : Offspring α → Prop
  | none => False
  | some (.inl x) => P x
  | some (.inr (x, y)) => P x ∧ P y

def eventA {n : ℕ} (t : Tree (n + 1)) : Prop := everyChild (fun _ => True) t
def eventB {n : ℕ} (t : Tree (n + 2)) : Prop := everyChild (@eventA n) t
def eventC {n : ℕ} (t : Tree (n + 3)) : Prop := everyChild (@eventB n) t

private theorem everyChild_mono {P Q : α → Prop} (h : ∀ a, P a → Q a) (t : Offspring α) :
    everyChild P t → everyChild Q t := by
  rcases t with _ | (x | ⟨x, y⟩)
  · exact id
  · exact h x
  · exact fun ht => ⟨h x ht.1, h y ht.2⟩

private theorem eventB_implies_eventA {n : ℕ} {t : Tree (n + 2)} (ht : eventB t) :
    eventA t := everyChild_mono (fun _ _ => trivial) t ht

theorem eventC_implies_eventB {n : ℕ} {t : Tree (n + 3)} (ht : eventC t) :
    eventB t := everyChild_mono (fun _ h => eventB_implies_eventA h) t ht

open Classical in
noncomputable def restrictWeight (P : α → Prop) (m : α → ℚ) (x : α) : ℚ :=
  if P x then m x else 0

private theorem restrict_growWeight (z q w : ℚ) (P : α → Prop) (m : α → ℚ) :
    restrictWeight (everyChild P) (growWeight z q w m) =
      growWeight 0 q w (restrictWeight P m) := by
  classical
  funext t
  rcases t with _ | (x | ⟨x, y⟩)
  · simp [restrictWeight, everyChild, growWeight]
  · by_cases hx : P x <;> simp [restrictWeight, everyChild, growWeight, hx]
  · by_cases hx : P x <;> by_cases hy : P y <;> simp [restrictWeight, everyChild, growWeight, hx, hy]

private theorem sum_growWeight [Fintype α] (z q w : ℚ) (m : α → ℚ) :
    (∑ x, growWeight z q w m x) = z + (q * (∑ x, m x) + w * (∑ x, m x) * (∑ x, m x)) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [growWeight, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum m m]
  ring

theorem treeWeight_normalized (s : Weights) (n : ℕ) : ∑ t, treeWeight s n t = 1 := by
  induction n with
  | zero => change (∑ _ : Unit, (1 : ℚ)) = 1; simp
  | succ n ih =>
    change (∑ t, growWeight (1 - s.q - s.w) s.q s.w (treeWeight s n) t) = 1
    rw [sum_growWeight, ih]
    ring

theorem eventA_mass (s : Weights) (n : ℕ) :
    (∑ t, restrictWeight eventA (treeWeight s (n + 1)) t) = s.a := by
  change (∑ t, restrictWeight (everyChild (fun _ => True))
    (growWeight (1 - s.q - s.w) s.q s.w (treeWeight s n)) t) = s.a
  rw [restrict_growWeight, sum_growWeight]
  simp only [restrictWeight, ite_true, treeWeight_normalized, mul_one, zero_add, Weights.a]

theorem eventB_mass (s : Weights) (n : ℕ) :
    (∑ t, restrictWeight eventB (treeWeight s (n + 2)) t) = s.b := by
  change (∑ t, restrictWeight (everyChild eventA)
    (growWeight (1 - s.q - s.w) s.q s.w (treeWeight s (n + 1))) t) = s.b
  rw [restrict_growWeight, sum_growWeight, eventA_mass, zero_add, Weights.b]

theorem eventC_mass (s : Weights) (n : ℕ) :
    (∑ t, restrictWeight eventC (treeWeight s (n + 3)) t) = s.c := by
  change (∑ t, restrictWeight (everyChild eventB)
    (growWeight (1 - s.q - s.w) s.q s.w (treeWeight s (n + 2))) t) = s.c
  rw [restrict_growWeight, sum_growWeight, eventB_mass, zero_add, Weights.c]

open Classical in
/-- Update a branch that satisfies `C`, after its parent survives. Three levels of the old
branch beyond the output depth determine which children to keep. -/
noncomputable def prune : (n : ℕ) → Tree (n + 3) → Tree n
  | 0, _ => ()
  | n + 1, t => retain (fun x => if eventC x then some (prune n x) else none) t

open Classical in
/-- The pruned branch if it survives, with `none` denoting a removed child. -/
noncomputable def updateChild (n : ℕ) (x : Tree (n + 3)) : Option (Tree n) :=
  if eventC x then some (prune n x) else none

theorem updateChild_none (s : Weights) (n : ℕ) :
    imageWeight (updateChild n) (restrictWeight eventB (treeWeight s (n + 3))) none = s.d := by
  classical
  unfold Weights.d
  rw [← eventB_mass s (n + 1), ← eventC_mass s n, ← Finset.sum_sub_distrib]
  unfold imageWeight
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : eventC x
  · have hb := eventC_implies_eventB h
    simp [updateChild, restrictWeight, h, hb]
  · simp [updateChild, restrictWeight, h]

private theorem updateChild_some_mass (s : Weights) (n : ℕ) (x : Tree n) :
    imageWeight (updateChild n) (restrictWeight eventB (treeWeight s (n + 3))) (some x) =
      imageWeight (prune n) (restrictWeight eventC (treeWeight s (n + 3))) x := by
  classical
  unfold imageWeight
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : eventC y
  · have hb := eventC_implies_eventB h
    simp [updateChild, restrictWeight, h, hb]
  · simp [updateChild, restrictWeight, h]

/-- The unnormalized law of the pruned branch on `C`. Its total mass is `c`, so when `c > 0`
the conditional output has the updated offspring weights at every recorded depth. -/
theorem prune_law (s : Weights) (n : ℕ) (t : Tree n) :
    imageWeight (prune n) (restrictWeight eventC (treeWeight s (n + 3))) t =
      s.c * treeWeight s.next n t := by
  classical
  induction n with
  | zero =>
    change imageWeight (prune 0) (restrictWeight eventC (treeWeight s 3)) t = s.c * 1
    rw [mul_one, ← eventC_mass s 0]
    unfold imageWeight
    apply Finset.sum_congr rfl
    intro x _
    exact ite_eq_left (Subsingleton.elim (α := Unit) (prune 0 x) t)
  | succ n ih =>
    let m := restrictWeight eventB (treeWeight s (n + 3))
    have hSome (x : Tree n) : imageWeight (updateChild n) m (some x) =
        s.c * treeWeight s.next n x := (updateChild_some_mass s n x).trans (ih x)
    have hc : s.c = s.q * (s.d + s.c) + s.w * (s.d + s.c) * (s.d + s.c) := by
      rw [show s.d + s.c = s.b by simp [Weights.d]]
      rfl
    change imageWeight (retain (updateChild n)) (restrictWeight (everyChild eventB)
      (growWeight (1 - s.q - s.w) s.q s.w (treeWeight s (n + 3)))) t = _
    rw [restrict_growWeight]
    exact updatedWeights s.q s.w s.c s.d m (updateChild n) (treeWeight s.next n)
      (updateChild_none s n) hSome hc t

theorem updateChild_some (s : Weights) (n : ℕ) (x : Tree n) :
    imageWeight (updateChild n) (restrictWeight eventB (treeWeight s (n + 3))) (some x) =
      s.c * treeWeight s.next n x := (updateChild_some_mass s n x).trans (prune_law s n x)

def exactWeights (round : ℕ) : Weights :=
  let s := LeafCost.ExactState.run round
  ⟨s.q, s.w⟩

theorem exactWeights_next (round : ℕ) : (exactWeights round).next = exactWeights (round + 1) := by
  have h := (LeafCost.run_subtractions_nonneg round).1
  simp only [exactWeights, Weights.next, Weights.d, Weights.c, Weights.b, Weights.a,
    LeafCost.ExactState.run, LeafCost.ExactState.step, max_eq_right h, Weights.mk.injEq]
  constructor
  · ring
  · trivial

/-- The same unnormalized law expressed using the offspring coefficients in the exact cost
certificate, including the step where its clipped subtraction is known to be nonnegative. -/
theorem exact_prune_law (round n : ℕ) (t : Tree n) :
    imageWeight (prune n) (restrictWeight eventC (treeWeight (exactWeights round) (n + 3))) t =
      (exactWeights round).c * treeWeight (exactWeights (round + 1)) n t := by
  rw [prune_law, exactWeights_next]

end CubicLeafRule.BranchLaw
