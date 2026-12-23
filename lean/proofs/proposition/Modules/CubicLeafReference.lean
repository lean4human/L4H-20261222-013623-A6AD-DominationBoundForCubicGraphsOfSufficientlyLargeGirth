import CubicBallIso
import LeafRuleProbability

namespace CubicLeafRule

open SimpleGraph

/-- Any one reference graph with a suitable rooted ball suffices. Its
boundary vertices need not have degree three. -/
theorem target_of_reference_rate {U : Type} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (root : U) (hInterior : CubicInterior H root 61)
    (hGirth : (124 : ℕ∞) ≤ H.egirth)
    (hRate : outputRate H root 20 ({0} : Set (Fin 16)) ≤ (2999 : ℚ) / 10000) :
    cubicDominationStatement := by
  apply target_of_twenty_round_rates
  intro V _ G _ hCubic hGraphGirth v
  have hInterior' : CubicInterior G v 61 := fun u _ => hCubic u
  let e := cubicInteriorBallIso hInterior' hInterior hGraphGirth hGirth
  have hRoot : (e ⟨v, by simp [closedBall]⟩).val = root :=
    cubicInteriorBallIso_root hInterior' hInterior hGraphGirth hGirth
  exact (outputRate_rooted_iso v root 20 ({0} : Set (Fin 16)) e hRoot).trans_le hRate

end CubicLeafRule
