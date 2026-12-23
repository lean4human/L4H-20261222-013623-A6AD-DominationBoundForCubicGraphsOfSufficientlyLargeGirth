import CubicReferenceTree
import LeafCostSound

namespace CubicLeafRule

open SimpleGraph

variable {V A Ω : Type}

/-- Probability of an event under the uniform distribution on a finite type. -/
noncomputable def eventRate (E : Set Ω) : ℚ := (E.ncard : ℚ) / Nat.card Ω

private theorem eventRate_union [Finite Ω] {E F : Set Ω} (h : Disjoint E F) :
    eventRate (E ∪ F) = eventRate E + eventRate F := by
  unfold eventRate
  rw [Set.ncard_union_eq h, Nat.cast_add, add_div]

private theorem selectedBefore_succ (G : SimpleGraph V) (S : Set V) (t : ℕ) :
    selectedBefore G S (t + 1) = selectedBefore G S t ∪ chosen G (remaining G S t) := by
  apply Set.ext
  intro v
  change (v ∈ S ∨ ∃ j < t + 1, v ∈ chosen G (remaining G S j)) ↔
    (v ∈ S ∨ ∃ j < t, v ∈ chosen G (remaining G S j)) ∨ v ∈ chosen G (remaining G S t)
  constructor
  · rintro (h | ⟨j, hj, hv⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact Or.inl (Or.inr ⟨j, h, hv⟩)
      · exact Or.inr hv
  · rintro ((h | ⟨j, hj, hv⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self t), hv⟩
    · exact Or.inr ⟨t, Nat.lt_succ_self t, h⟩

private theorem selectedBefore_disjoint_remaining (G : SimpleGraph V) (S : Set V) (t : ℕ) :
    Disjoint (selectedBefore G S t) (remaining G S t) := by
  induction t with
  | zero =>
    refine Set.disjoint_left.mpr fun v hSel hRem => ?_
    have hs : v ∈ S := by simpa [selectedBefore] using hSel
    exact hRem (Or.inl hs)
  | succ t ih =>
    refine Set.disjoint_left.mpr fun v hSel hRem => ?_
    rw [selectedBefore_succ] at hSel
    rcases hSel with hOld | hNew
    · exact Set.disjoint_left.mp ih hOld hRem.1
    · exact hRem.2 (Or.inl hNew)

private theorem disjoint_label_events {f : Ω → Set V} {g : Ω → Set V} (v : V)
    (h : ∀ labels, Disjoint (f labels) (g labels)) :
    Disjoint {labels | v ∈ f labels} {labels | v ∈ g labels} :=
  Set.disjoint_left.mpr fun labels hf hg => Set.disjoint_left.mp (h labels) hf hg

noncomputable def seedRate (v : V) (labels : Set A) : ℚ :=
  eventRate {f : V → A | f v ∈ labels}

noncomputable def survivorRate (G : SimpleGraph V) (v : V) (labels : Set A) (t : ℕ) : ℚ :=
  eventRate {f : V → A | v ∈ remaining G (f ⁻¹' labels) t}

noncomputable def roundRate (G : SimpleGraph V) (v : V) (labels : Set A) (t : ℕ) : ℚ :=
  eventRate {f : V → A | v ∈ chosen G (remaining G (f ⁻¹' labels) t)}

private noncomputable def accumulatedRate (G : SimpleGraph V) (v : V) (labels : Set A) (t : ℕ) : ℚ :=
  eventRate {f : V → A | v ∈ selectedBefore G (f ⁻¹' labels) t}

private theorem accumulatedRate_zero (G : SimpleGraph V) (v : V) (labels : Set A) :
    accumulatedRate G v labels 0 = seedRate v labels := by
  unfold accumulatedRate seedRate
  congr 1
  ext f
  simp [selectedBefore]

private theorem accumulatedRate_succ [Finite V] [Finite A]
    (G : SimpleGraph V) (v : V) (labels : Set A) (t : ℕ) :
    accumulatedRate G v labels (t + 1) = accumulatedRate G v labels t + roundRate G v labels t := by
  have h (f : V → A) : Disjoint (selectedBefore G (f ⁻¹' labels) t)
      (chosen G (remaining G (f ⁻¹' labels) t)) :=
    (selectedBefore_disjoint_remaining G _ t).mono_right fun _ hu => hu.1
  unfold accumulatedRate roundRate
  simp only [selectedBefore_succ]
  exact eventRate_union (disjoint_label_events v h)

private theorem outputRate_split [Finite V] [Finite A]
    (G : SimpleGraph V) (v : V) (labels : Set A) (t : ℕ) :
    outputRate G v t labels = accumulatedRate G v labels t + survivorRate G v labels t := by
  change eventRate ({f : V → A | v ∈ selectedBefore G (f ⁻¹' labels) t} ∪
    {f : V → A | v ∈ remaining G (f ⁻¹' labels) t}) = _
  exact eventRate_union (disjoint_label_events v fun f =>
    selectedBefore_disjoint_remaining G (f ⁻¹' labels) t)

theorem seedRate_one_of_sixteen [Finite V] (v : V) :
    seedRate v ({0} : Set (Fin 16)) = 1 / 16 := by
  classical
  let labels : Set (Fin 16) := {0}
  let other := {u : V // u ≠ v} → Fin 16
  let e := Equiv.piSplitAt v (fun _ => Fin 16)
  let eHit : {f : V → Fin 16 // f v ∈ labels} ≃ labels × other :=
    (e.subtypeEquiv (fun _ => Iff.rfl)).trans Equiv.prodSubtypeFstEquivSubtypeProd
  have hHits := (Nat.card_congr eHit).trans (Nat.card_prod labels other)
  have hFull := (Nat.card_congr e).trans (Nat.card_prod (Fin 16) other)
  change (Nat.card {f : V → Fin 16 // f v ∈ labels} : ℚ) / Nat.card (V → Fin 16) = _
  rw [hHits, hFull]
  have hNonzero : (Nat.card other : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := other)).ne'
  have hLabel : Nat.card labels = 1 := Set.ncard_singleton _
  push_cast
  rw [hLabel, Nat.card_fin]
  exact mul_div_mul_right 1 16 hNonzero

/-- Constraining every coordinate in a finite set multiplies its single-coordinate rate. -/
theorem eventRate_all [Finite V] [Finite A] [Nonempty A] (B : Set V) (S : Set A) :
    eventRate {f : V → A | ∀ u : B, f u ∈ S} =
      ((S.ncard : ℚ) / Nat.card A) ^ B.ncard := by
  classical
  let split := Equiv.piEquivPiSubtypeProd (fun v => v ∈ B) (fun _ => A)
  let hits : {f : V → A // ∀ u : B, f u ∈ S} ≃ (B → S) × ((Bᶜ : Set V) → A) :=
    (split.subtypeEquiv (fun _ => Iff.rfl)).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd.trans
        (Equiv.prodCongr Equiv.subtypePiEquivPi (Equiv.refl _)))
  change (Nat.card {f : V → A // ∀ u : B, f u ∈ S} : ℚ) / Nat.card (V → A) = _
  rw [Nat.card_congr hits, Nat.card_congr split, Nat.card_prod, Nat.card_prod]
  push_cast
  change (Nat.card (B → S) : ℚ) * Nat.card ((Bᶜ : Set V) → A) /
    ((Nat.card (B → A) : ℚ) * Nat.card ((Bᶜ : Set V) → A)) = _
  have hNonzero : (Nat.card ((Bᶜ : Set V) → A) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := (Bᶜ : Set V) → A)).ne'
  rw [mul_div_mul_right _ _ hNonzero, Nat.card_fun, Nat.card_fun]
  push_cast
  rw [div_pow]
  rfl

theorem survivorRate_zero_of_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (h : G.degree v = 3) :
    survivorRate G v ({0} : Set (Fin 16)) 0 = (15 / 16 : ℚ) ^ 4 := by
  let B := insert v (G.neighborSet v)
  let S := ({0} : Set (Fin 16))ᶜ
  have hEvents : {f : V → Fin 16 | v ∈ remaining G (f ⁻¹' ({0} : Set (Fin 16))) 0} =
      {f : V → Fin 16 | ∀ u : B, f u ∈ S} := by
    ext f
    simp only [Set.mem_ofPred_eq, remaining, Set.mem_compl_iff, closedNeighborhood,
      Set.mem_preimage, not_or, not_exists]
    change (f v ∉ ({0} : Set (Fin 16)) ∧
      ∀ u, ¬ (f u ∈ ({0} : Set (Fin 16)) ∧ G.Adj v u)) ↔ ∀ u : B, f u ∈ S
    constructor
    · intro hf u
      rcases u.property with hu | hu
      · simpa [S, hu] using hf.1
      · exact fun hs => hf.2 u ⟨hs, hu⟩
    · intro hf
      exact ⟨hf ⟨v, Set.mem_insert _ _⟩, fun u hu => hf ⟨u, Or.inr hu.2⟩ hu.1⟩
  unfold survivorRate
  rw [hEvents, eventRate_all]
  have hB : B.ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp : v ∉ G.neighborSet v), ncard_neighborSet, h]
  have hS : S.ncard = 15 := by simp [S, Set.ncard_compl]
  rw [hB, hS, Nat.card_fin]
  norm_num

theorem tree_survivorRate_zero :
    survivorRate (ReferenceTree.graph 61) (ReferenceTree.root 61) ({0} : Set (Fin 16)) 0 =
      let s := LeafCost.ExactState.run 0; s.x0 + s.x1 + s.x2 + s.x3 := by
  rw [survivorRate_zero_of_degree]
  · norm_num [LeafCost.ExactState.run, LeafCost.ExactState.initial]
  · exact ReferenceTree.cubicInterior 61 _ (by simp)

/-- To identify the output rate with the rational recurrence, it suffices to account for each
round's new selections and the vertices that survive at the end. -/
theorem outputRate_of_roundRates [Finite V] (G : SimpleGraph V) (v : V) (t : ℕ)
    (hRound : ∀ j < t, roundRate G v ({0} : Set (Fin 16)) j =
      (LeafCost.ExactState.run (j + 1)).cost - (LeafCost.ExactState.run j).cost)
    (hRemain : survivorRate G v ({0} : Set (Fin 16)) t =
      let s := LeafCost.ExactState.run t; s.x0 + s.x1 + s.x2 + s.x3) :
    outputRate G v t ({0} : Set (Fin 16)) = (LeafCost.ExactState.run t).total := by
  have hAccumulated (j : ℕ) (hj : j ≤ t) :
      accumulatedRate G v ({0} : Set (Fin 16)) j = (LeafCost.ExactState.run j).cost := by
    induction j with
    | zero => rw [accumulatedRate_zero, seedRate_one_of_sixteen]; rfl
    | succ j ih =>
      rw [accumulatedRate_succ, ih (by omega), hRound j (by omega)]
      ring
  rw [outputRate_split, hAccumulated t le_rfl, hRemain]
  unfold LeafCost.ExactState.total
  ring

theorem target_of_tree_roundRates
    (hRound : ∀ j < 20, roundRate (ReferenceTree.graph 61) (ReferenceTree.root 61)
      ({0} : Set (Fin 16)) j =
        (LeafCost.ExactState.run (j + 1)).cost - (LeafCost.ExactState.run j).cost)
    (hRemain : survivorRate (ReferenceTree.graph 61) (ReferenceTree.root 61)
      ({0} : Set (Fin 16)) 20 =
        let s := LeafCost.ExactState.run 20; s.x0 + s.x1 + s.x2 + s.x3) :
    cubicDominationStatement := by
  apply ReferenceTree.target_of_tree_rate
  rw [outputRate_of_roundRates _ _ _ hRound hRemain]
  exact LeafCost.exact_twenty_round_bound.le

end CubicLeafRule
