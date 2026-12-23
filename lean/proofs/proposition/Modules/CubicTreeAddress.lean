import CubicReferenceTree

namespace CubicLeafRule.ReferenceTree

private def bitValue (bit : Bool) : ℕ := if bit then 1 else 0

/-- A nonroot address keeps the first branch (three choices) and the subsequent binary edges. -/
abbrev Address (depth : ℕ) := Option (Fin 3 × {path : List Bool // path.length < depth})

private def decode (base : ℕ) (path : List Bool) : ℕ :=
  path.foldl (fun n bit => 2 * n + bitValue bit) base

private theorem decode_snoc (base : ℕ) (path : List Bool) (bit : Bool) :
    decode base (path ++ [bit]) = 2 * decode base path + bitValue bit := by
  simp [decode, List.foldl_append]

private theorem decode_bounds (base : ℕ) (path : List Bool) :
    base * 2 ^ path.length ≤ decode base path ∧ decode base path < (base + 1) * 2 ^ path.length := by
  induction path using List.reverseRecOn with
  | nil => simp [decode]
  | append_singleton path bit ih =>
    rw [decode_snoc, List.length_append, List.length_singleton, pow_succ, ← Nat.mul_assoc,
      ← Nat.mul_assoc]
    rcases ih with ⟨_, _⟩
    cases bit <;> simp only [bitValue, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] <;> omega

private def heapAddress (branch : Fin 3) (path : List Bool) : ℕ :=
  decode (branch.val + 3) path

private theorem heapAddress_layer (branch : Fin 3) (path : List Bool) :
    3 * 2 ^ path.length ≤ heapAddress branch path ∧
      heapAddress branch path < 3 * 2 ^ (path.length + 1) := by
  obtain ⟨hLow, hHigh⟩ := decode_bounds (branch.val + 3) path
  have hBranch : branch.val + 3 + 1 ≤ 6 := by omega
  have hLow' := Nat.mul_le_mul_right (2 ^ path.length) (show 3 ≤ branch.val + 3 by omega)
  have hHigh' := Nat.mul_le_mul_right (2 ^ path.length) hBranch
  rw [show 3 * 2 ^ (path.length + 1) = 6 * 2 ^ path.length by rw [pow_succ]; ring]
  exact ⟨hLow'.trans hLow, hHigh.trans_le hHigh'⟩

private theorem heapAddress_ge_three (b : Fin 3) (p : List Bool) : 3 ≤ heapAddress b p := by
  have h := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.zero_le p.length)
  exact (Nat.mul_le_mul_left 3 h).trans (heapAddress_layer b p).1

private theorem decode_eq_length (a b : ℕ) (p q : List Bool) (h : p.length = q.length)
    (hEq : decode a p = decode b q) : a = b ∧ p = q := by
  induction p using List.reverseRecOn generalizing q with
  | nil =>
    have hq : q = [] := List.length_eq_zero_iff.mp h.symm
    subst q
    exact ⟨hEq, rfl⟩
  | append_singleton p v ih =>
    rcases q.eq_nil_or_concat' with rfl | ⟨q, w, rfl⟩
    · simp at h
    simp only [List.length_append, List.length_singleton, Nat.succ.injEq] at h
    rw [decode_snoc, decode_snoc] at hEq
    have hParity : decode a p = decode b q ∧ v = w := by
      cases v <;> cases w <;> simp [bitValue] at hEq ⊢ <;> omega
    obtain ⟨rfl, rfl⟩ := ih q h hParity.1
    exact ⟨rfl, by rw [hParity.2]⟩

private theorem heapAddress_injective {b c : Fin 3} {p q : List Bool}
    (h : heapAddress b p = heapAddress c q) : b = c ∧ p = q := by
  have hLength (b c : Fin 3) (p q : List Bool) (hEq : heapAddress b p = heapAddress c q) :
      p.length ≤ q.length := by
    by_contra hh
    have hPow := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show q.length + 1 ≤ p.length by omega)
    have hLt := (heapAddress_layer c q).2.trans_le <|
      (Nat.mul_le_mul_left 3 hPow).trans (heapAddress_layer b p).1
    exact hLt.not_ge hEq.le
  obtain ⟨hBase, hp⟩ := decode_eq_length _ _ p q
    (le_antisymm (hLength b c p q h) (hLength c b q p h.symm)) h
  exact ⟨Fin.ext (Nat.add_right_cancel hBase), hp⟩

private theorem heapAddress_surjective (z : ℕ) (hz : 3 ≤ z) :
    ∃ b p, heapAddress b p = z := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases hl : z < 6
    · exact ⟨⟨z - 3, by omega⟩, [], by
        change z - 3 + 3 = z
        omega⟩
    · obtain ⟨b, p, hp⟩ := ih (z / 2) (by omega) (by omega)
      use b, p ++ [decide (z % 2 = 1)]
      unfold heapAddress at hp ⊢
      rw [decode_snoc, hp]
      unfold bitValue
      by_cases hOdd : z % 2 = 1 <;> simp [hOdd] <;> omega

private theorem size_add_two (depth : ℕ) : size depth + 2 = 3 * 2 ^ depth := by
  induction depth with
  | zero => decide
  | succ depth ih =>
    rw [size, pow_succ, ← Nat.mul_assoc, ← ih]
    omega

private theorem vertex_index_lt {depth : ℕ} (b : Fin 3) (p : List Bool) (hp : p.length < depth) :
    heapAddress b p - 2 < size depth := by
  have hPow := Nat.pow_le_pow_right (show 0 < 2 by decide) hp
  have h := (heapAddress_layer b p).2.trans_le (Nat.mul_le_mul_left 3 hPow)
  rw [← size_add_two] at h
  have := heapAddress_ge_three b p
  omega

def vertexOf (depth : ℕ) : Address depth → Fin (size depth)
  | none => root depth
  | some (b, p) => ⟨heapAddress b p.val - 2, vertex_index_lt b p.val p.property⟩

theorem vertexOf_bijective (depth : ℕ) : Function.Bijective (vertexOf depth) := by
  constructor
  · intro x y h
    rcases x with _ | ⟨b, p⟩ <;> rcases y with _ | ⟨c, q⟩
    · rfl
    · have hVal := congrArg Fin.val h
      change 0 = heapAddress c q.val - 2 at hVal
      have := heapAddress_ge_three c q.val
      omega
    · have hVal := congrArg Fin.val h
      change heapAddress b p.val - 2 = 0 at hVal
      have := heapAddress_ge_three b p.val
      omega
    · have hVal := congrArg Fin.val h
      change heapAddress b p.val - 2 = heapAddress c q.val - 2 at hVal
      have hbp := heapAddress_ge_three b p.val
      have hcq := heapAddress_ge_three c q.val
      obtain ⟨rfl, hpq⟩ := heapAddress_injective (show heapAddress b p.val = heapAddress c q.val by omega)
      rw [show p = q from Subtype.ext hpq]
  · intro v
    by_cases h : v.val = 0
    · exact ⟨none, Fin.ext h.symm⟩
    · obtain ⟨b, p, hp⟩ := heapAddress_surjective (v.val + 2) (by omega)
      have hLength : p.length < depth := by
        by_contra hLong
        have hPow := Nat.pow_le_pow_right (show 0 < 2 by decide) (show depth ≤ p.length by omega)
        have hLower := (Nat.mul_le_mul_left 3 hPow).trans (heapAddress_layer b p).1
        rw [← size_add_two, hp] at hLower
        have := v.isLt
        omega
      exact ⟨some (b, ⟨p, hLength⟩), Fin.ext (by change heapAddress b p - 2 = v.val; omega)⟩

noncomputable def addressEquiv (depth : ℕ) : Address depth ≃ Fin (size depth) :=
  Equiv.ofBijective (vertexOf depth) (vertexOf_bijective depth)

/-- Parent addresses remove the last binary edge, or reach the root from a first branch. -/
def parentAddress {depth : ℕ} : Address depth → Address depth
  | none => none
  | some (b, p) =>
    if p.val = [] then none else
      some (b, ⟨p.val.dropLast, (by simp only [List.length_dropLast]; omega)⟩)

private theorem heapAddress_snoc_parent (b : Fin 3) (p : List Bool) (j : Bool) :
    (heapAddress b (p ++ [j]) - 2 - 2) / 2 = heapAddress b p - 2 := by
  have ha := heapAddress_ge_three b p
  change (decode (b.val + 3) (p ++ [j]) - 2 - 2) / 2 = decode (b.val + 3) p - 2
  rw [decode_snoc]
  cases j <;> simp [bitValue] <;> omega

theorem parentAddress_value {depth : ℕ} (a : Address depth) :
    (vertexOf depth (parentAddress a)).val = ((vertexOf depth a).val - 2) / 2 := by
  rcases a with _ | ⟨b, p⟩
  · simp [parentAddress, vertexOf, root]
  · by_cases h : p.val = []
    · simp only [parentAddress, h, ite_true, vertexOf]
      change 0 = (heapAddress b [] - 2 - 2) / 2
      change 0 = (b.val + 3 - 2 - 2) / 2
      have := b.isLt
      omega
    · simp only [parentAddress, h, ite_false, vertexOf]
      have hp := heapAddress_snoc_parent b p.val.dropLast (p.val.getLast h)
      rw [List.dropLast_append_getLast h] at hp
      exact hp.symm

private theorem vertexOf_pos_iff {depth : ℕ} (a : Address depth) :
    0 < (vertexOf depth a).val ↔ a ≠ none := by
  rcases a with _ | ⟨b, p⟩
  · simp [vertexOf, root]
  · have h := heapAddress_ge_three b p.val
    simp [vertexOf]
    omega

/-- Under `addressEquiv`, the graph edges are exactly the edges to a nonroot address's parent. -/
theorem adj_iff_parentAddress {depth : ℕ} (a b : Address depth) :
    (graph depth).Adj (vertexOf depth a) (vertexOf depth b) ↔
      (b ≠ none ∧ parentAddress b = a) ∨ (a ≠ none ∧ parentAddress a = b) := by
  change (0 < (vertexOf depth b).val ∧ ((vertexOf depth b).val - 2) / 2 = (vertexOf depth a).val) ∨
      (0 < (vertexOf depth a).val ∧ ((vertexOf depth a).val - 2) / 2 = (vertexOf depth b).val) ↔ _
  rw [vertexOf_pos_iff, vertexOf_pos_iff, ← parentAddress_value b, ← parentAddress_value a]
  have hInjective : Function.Injective fun x : Address depth => (vertexOf depth x).val :=
    Fin.val_injective.comp (vertexOf_bijective depth).1
  rw [hInjective.eq_iff, hInjective.eq_iff]

end CubicLeafRule.ReferenceTree
