import DegreeLaw

namespace CubicLeafRule.ForestLaw

open ReferenceTree AddressRoot AddressSeed BranchLaw WeightedBranches RootSupport RootTransition
  DegreeLaw

variable {depth : ℕ}

noncomputable def actualForest (h : 0 < depth) (r n : ℕ) (f : Address depth → Fin 16) :
    Option (RootBranches n) :=
  forest (remaining (AddressGraph.graph depth) (f ⁻¹' ({0} : Set (Fin 16))) r) h n

noncomputable def uniformWeight (depth : ℕ) (_ : Address depth → Fin 16) : ℚ :=
  1 / Nat.card (Address depth → Fin 16)

theorem actualForest_step (h : 0 < depth) (r n : ℕ) (hFit : n + 3 < depth) :
    actualForest h (r + 1) n = fun f => (actualForest h r (n + 3) f).bind (step n) := by
  funext f
  unfold actualForest
  rw [LeafRound.remaining_succ]
  exact forest_survivors _ h n hFit

/-- The actual seeded reference graph has the factored root law after any supported number
of rounds. Its remaining depth includes the extra layer needed at the initial seeding. -/
theorem actualForest_mass (h : 0 < depth) (r n : ℕ) (hFit : n + 3 * r + 2 = depth)
    (out : RootBranches n) :
    imageWeight (actualForest h r n) (uniformWeight depth) (some out) =
      supportOrbit r (support out) * shapeMass (exactWeights r) n out := by
  induction r generalizing n with
  | zero =>
    have hd : n + 2 = depth := by omega
    subst depth
    have hForest : actualForest h 0 n = fun f => initialForest (SeedLaw.seedStatus ∘ f) n (by omega) := by
      funext f
      unfold actualForest
      rw [← uniform_seeds]
      exact initial_forest_eq (SeedLaw.seedStatus ∘ f) n (by omega)
    rw [hForest, supportOrbit]
    exact uniform_seed_factor n out
  | succ r ih =>
    have hStepFit : n + 3 < depth := by omega
    have hBeforeFit : n + 3 + 3 * r + 2 = depth := by omega
    rw [actualForest_step h r n hStepFit, supportOrbit]
    rw [step_preserves (exactWeights r) n (actualForest h r (n + 3)) (uniformWeight depth)
      (supportOrbit r) (ih (n + 3) hBeforeFit) out, exactWeights_next]

end CubicLeafRule.ForestLaw
