import LeafRuleTransfer
import CubicLeafAveraging
import Mathlib.SetTheory.Cardinal.Finite

namespace CubicLeafRule

open SimpleGraph

variable {V W A : Type} {G : SimpleGraph V} {H : SimpleGraph W}

private def vertexChosen (G : SimpleGraph V) (root : V) (t : ℕ)
    (seedLabels : Set A) (labels : V → A) : Prop :=
  root ∈ leafRule G (labels ⁻¹' seedLabels) t

noncomputable def outputRate (G : SimpleGraph V) (root : V) (t : ℕ) (seedLabels : Set A) : ℚ :=
  (Nat.card {labels : V → A // vertexChosen G root t seedLabels labels} : ℚ) / Nat.card (V → A)

/-- Under independent uniform labels, outside labels contribute the same
factor to the count of hits and to the size of the outcome space. -/
theorem outputRate_on_ball [Finite V] [Finite A] [Nonempty A]
    (G : SimpleGraph V) (root : V) (t : ℕ) (seedLabels : Set A) :
    outputRate G root t seedLabels =
      outputRate (G.induce (closedBall G root (1 + 3 * t)))
        ⟨root, by simp [closedBall]⟩ t seedLabels := by
  classical
  let B := closedBall G root (1 + 3 * t)
  let rootB : B := ⟨root, by simp [B, closedBall]⟩
  let split := Equiv.piEquivPiSubtypeProd (fun v => v ∈ B) (fun _ => A)
  let inner (labels : B → A) := vertexChosen (G.induce B) rootB t seedLabels labels
  let e : {labels : V → A // vertexChosen G root t seedLabels labels} ≃
      {labels : B → A // inner labels} × ((Bᶜ : Set V) → A) :=
    (split.subtypeEquiv (fun labels => leafRule_on_ball G (labels ⁻¹' seedLabels) root t)).trans
      Equiv.prodSubtypeFstEquivSubtypeProd
  have hHits := (Nat.card_congr e).trans (Nat.card_prod _ _)
  have hFull := (Nat.card_congr split).trans (Nat.card_prod _ _)
  change ((Nat.card {labels : V → A // vertexChosen G root t seedLabels labels} : ℚ) /
    Nat.card (V → A)) = (Nat.card {labels : B → A // inner labels} : ℚ) / Nat.card (B → A)
  rw [hHits, hFull]
  push_cast
  have hNonzero : (Nat.card ((Bᶜ : Set V) → A) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := (Bᶜ : Set V) → A)).ne'
  exact mul_div_mul_right _ _ hNonzero

theorem outputRate_iso (e : G ≃g H) (root : V) (t : ℕ) (seedLabels : Set A) :
    outputRate G root t seedLabels = outputRate H (e root) t seedLabels := by
  let changeLabels := Equiv.arrowCongr e.toEquiv (Equiv.refl A)
  have hPreserve (labels : V → A) : vertexChosen G root t seedLabels labels ↔
      vertexChosen H (e root) t seedLabels (changeLabels labels) := by
    have hLabels : e ⁻¹' (changeLabels labels ⁻¹' seedLabels) = labels ⁻¹' seedLabels := by
      ext v
      change labels (e.symm (e v)) ∈ seedLabels ↔ labels v ∈ seedLabels
      rw [e.symm_apply_apply]
    unfold vertexChosen
    rw [← hLabels, ← leafRule_iso e]
    rfl
  unfold outputRate
  rw [Nat.card_congr (changeLabels.subtypeEquiv hPreserve), Nat.card_congr changeLabels]

/-- The marginal probability depends only on the rooted ball of radius
1+3t, even when the ambient graphs have different orders. -/
theorem outputRate_rooted_iso [Finite V] [Finite W] [Finite A] [Nonempty A]
    (root : V) (otherRoot : W) (t : ℕ) (seedLabels : Set A)
    (e : G.induce (closedBall G root (1 + 3 * t)) ≃g H.induce (closedBall H otherRoot (1 + 3 * t)))
    (hRoot : (e ⟨root, by simp [closedBall]⟩).val = otherRoot) :
    outputRate G root t seedLabels = outputRate H otherRoot t seedLabels := by
  rw [outputRate_on_ball G root t seedLabels, outputRate_on_ball H otherRoot t seedLabels]
  rw [outputRate_iso e]
  have h : e ⟨root, by simp [closedBall]⟩ = ⟨otherRoot, by simp [closedBall]⟩ := Subtype.ext hRoot
  rw [h]

open Classical in
theorem target_of_twenty_round_rates
    (hRate : ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → (124 : ℕ∞) ≤ G.egirth → ∀ v : W,
      outputRate G v 20 ({0} : Set (Fin 16)) ≤ (2999 : ℚ) / 10000) :
    cubicDominationStatement := by
  apply target_of_twenty_round_marginals
  intro W _ G _ hCubic hGirth v
  have hBound := hRate W G hCubic hGirth v
  unfold outputRate vertexChosen at hBound
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hBound
  have hCross := (div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := W → Fin 16))
    (by norm_num : (0 : ℚ) < 10000)).mp hBound
  rw [mul_comm _ (10000 : ℚ)] at hCross
  exact_mod_cast hCross

end CubicLeafRule
