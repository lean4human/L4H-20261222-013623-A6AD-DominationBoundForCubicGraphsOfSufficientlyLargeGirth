import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace CubicLeafRule.WeightedBranches

variable {α β γ α' β' : Type}

/-- The ordered children at one vertex of a binary tree. -/
abbrev Offspring (α : Type) := Option (α ⊕ α × α)

def single (x : α) : Offspring α := some (.inl x)

def pair (x y : α) : Offspring α := some (.inr (x, y))

def keepPair : Option α → Option α → Offspring α
  | none, none => none
  | some x, none => single x
  | none, some y => single y
  | some x, some y => pair x y

/-- Apply a survival test and the recursive update to each child. Surviving children keep
their order when a sibling is removed. -/
def retain (f : α → Option β) : Offspring α → Offspring β
  | none => none
  | some (.inl x) => (f x).map Sum.inl
  | some (.inr (x, y)) => keepPair (f x) (f y)

/-- The weight of an ordered list of children, with independent child weights. -/
def growWeight (z q w : ℚ) (m : α → ℚ) : Offspring α → ℚ
  | none => z
  | some (.inl x) => q * m x
  | some (.inr (x, y)) => w * (m x * m y)

open Classical in
noncomputable def imageWeight [Fintype α] (f : α → β) (m : α → ℚ) (y : β) : ℚ :=
  ∑ x, if f x = y then m x else 0

theorem imageWeight_comp [Fintype α] [Fintype β]
    (f : α → β) (g : β → γ) (m : α → ℚ) (z : γ) :
    imageWeight (g ∘ f) m z = imageWeight g (imageWeight f m) z := by
  classical
  let summand (y : β) (x : α) := if g y = z ∧ f x = y then m x else 0
  have hInner (y : β) : (if g y = z then imageWeight f m y else 0) = ∑ x, summand y x := by
    by_cases hy : g y = z <;> simp [summand, hy, imageWeight]
  rw [imageWeight]
  change (∑ x, if g (f x) = z then m x else 0) = (∑ y, if g y = z then imageWeight f m y else 0)
  simp_rw [hInner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : g (f x) = z
  · simp only [summand, hx, ite_true]
    rw [Finset.sum_eq_single (f x)]
    · simp [hx]
    · intro y _ hne
      simp [Ne.symm hne]
    · simp
  · have hZero (y : β) : summand y x = 0 := by
      by_cases hy : f x = y
      · subst y
        simp [summand, hx]
      · simp [summand, hy]
    simp [hx, hZero]

theorem imageWeight_prod [Fintype α] [Fintype β]
    (f : α → α') (g : β → β') (m : α → ℚ) (n : β → ℚ) (p : α' × β') :
    imageWeight (fun x : α × β => (f x.1, g x.2)) (fun x => m x.1 * n x.2) p =
      imageWeight f m p.1 * imageWeight g n p.2 := by
  classical
  simp only [imageWeight, Fintype.sum_prod_type, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [Prod.ext_iff]
  by_cases hx : f x = p.1 <;> by_cases hy : g y = p.2 <;> simp [hx, hy]

theorem imageWeight_coordinates {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (f : ι → α → β) (m : ι → α → ℚ) (out : ι → β) :
    imageWeight (fun (x : ι → α) i => f i (x i)) (fun x => ∏ i, m i (x i)) out =
      ∏ i, imageWeight (f i) (m i) (out i) := by
  classical
  simp only [imageWeight]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fintype.prod_ite_zero, funext_iff]

private theorem imageWeight_mapSingle [Fintype α] (m : Option α → ℚ) (s : Offspring α) :
    imageWeight (Option.map Sum.inl) m s =
      match s with
      | none => m none
      | some (.inl x) => m (some x)
      | some (.inr _) => 0 := by
  classical
  rcases s with _ | (x | p) <;> simp [imageWeight]

theorem imageWeight_keepPair [Fintype α] (m : Option α → ℚ) (s : Offspring α) :
    imageWeight (fun p : Option α × Option α => keepPair p.1 p.2)
        (fun p => m p.1 * m p.2) s =
      match s with
      | none => m none * m none
      | some (.inl x) => m (some x) * m none + m none * m (some x)
      | some (.inr (x, y)) => m (some x) * m (some y) := by
  classical
  rcases s with _ | (x | ⟨x, y⟩) <;>
    simp [imageWeight, Fintype.sum_prod_type, Fintype.sum_option, keepPair, single, pair, add_comm]
  have hFactor (u v : α) : (if u = x ∧ v = y then m (some u) * m (some v) else 0) =
      (if u = x then m (some u) else 0) * (if v = y then m (some v) else 0) := by
    by_cases hx : u = x <;> by_cases hy : v = y <;> simp [hx, hy]
  simp_rw [hFactor]
  rw [← Fintype.sum_mul_sum]
  simp

/-- If the old branch has a child, updating its children is a sum of the one-child and
two-child contributions. The child mass may already include a restriction to an event. -/
theorem retain_nonempty [Fintype α] [Fintype β] (q w : ℚ) (m : α → ℚ) (f : α → Option β)
    (s : Offspring β) :
    imageWeight (retain f) (growWeight 0 q w m) s =
      let g := imageWeight f m
      match s with
      | none => q * g none + w * (g none * g none)
      | some (.inl x) => q * g (some x) + w * (g (some x) * g none + g none * g (some x))
      | some (.inr (x, y)) => w * (g (some x) * g (some y)) := by
  classical
  have hSplit : imageWeight (retain f) (growWeight 0 q w m) s =
      q * imageWeight (Option.map Sum.inl ∘ f) m s +
        w * imageWeight ((fun p : Option β × Option β => keepPair p.1 p.2) ∘
          (fun x : α × α => (f x.1, f x.2))) (fun x => m x.1 * m x.2) s := by
    rcases s with _ | (x | p) <;>
      simp [imageWeight, Fintype.sum_option, Fintype.sum_sum_type, retain, growWeight,
        Finset.mul_sum, mul_ite]
    all_goals
      apply Finset.sum_congr rfl
      intro y _
      split <;> rename_i h
      all_goals first | exact ite_eq_left h | exact ite_eq_right h
  let pairOf (x : α × α) := (f x.1, f x.2)
  let collect (p : Option β × Option β) := keepPair p.1 p.2
  rw [hSplit, imageWeight_comp f (Option.map Sum.inl), imageWeight_comp pairOf collect]
  have hProd : imageWeight pairOf (fun x => m x.1 * m x.2) =
      fun p => imageWeight f m p.1 * imageWeight f m p.2 :=
    funext (imageWeight_prod f f m m)
  rw [hProd]
  rw [imageWeight_mapSingle, imageWeight_keepPair]
  rcases s with _ | (x | ⟨x, y⟩) <;> first | rfl | simp

/-- Updating the offspring weights inside event `C`. Weight `d` is the contribution of a child
in `B \ C`, `c` is the contribution of `C`, and `b = d + c` is the weight of `B`. -/
theorem updatedWeights [Fintype α] [Fintype β] (q w c d : ℚ) (m : α → ℚ) (f : α → Option β)
    (n : β → ℚ) (hNone : imageWeight f m none = d)
    (hSome : ∀ x, imageWeight f m (some x) = c * n x)
    (hc : c = q * (d + c) + w * (d + c) * (d + c)) (s : Offspring β) :
    imageWeight (retain f) (growWeight 0 q w m) s =
      c * growWeight (1 - (q + 2 * w * d) - w * c) (q + 2 * w * d) (w * c) n s := by
  rw [retain_nonempty]
  rcases s with _ | (x | ⟨x, y⟩)
  · simp only [hNone, growWeight]
    linear_combination -hc
  · simp only [hNone, hSome, growWeight]
    ring
  · simp only [hSome, growWeight]
    ring

end CubicLeafRule.WeightedBranches
