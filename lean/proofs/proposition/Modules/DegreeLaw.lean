import RootTransition

namespace CubicLeafRule.DegreeLaw

open BranchLaw RootLaw RootSupport RootTransition

def degreeWeight (m : Finset (Fin 3) → ℚ) (j : ℕ) : ℚ :=
  ∑ J ∈ (Finset.univ : Finset (Fin 3)).powersetCard j, m J

private def degreeIndex (J : Finset (Fin 3)) : Fin 4 :=
  ⟨J.card, (Finset.card_le_univ J).trans_lt (by decide)⟩

theorem sum_by_degree (m : Finset (Fin 3) → ℚ) (f : ℕ → ℚ) :
    (∑ K, m K * f K.card) = ∑ j : Fin 4, degreeWeight m j.val * f j.val := by
  classical
  rw [← Fintype.sum_fiberwise degreeIndex]
  apply Finset.sum_congr rfl
  intro j _
  have hSets (K : Finset (Fin 3)) :
      K ∈ (Finset.univ : Finset (Fin 3)).powersetCard j.val ↔ degreeIndex K = j := by
    simp [Finset.mem_powersetCard, Fin.ext_iff, degreeIndex]
  rw [← Finset.sum_subtype _ hSets (fun K => m K * f K.card), degreeWeight, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro K hK
  rw [(Finset.mem_powersetCard.mp hK).2]

theorem seed_degreeWeight (r : ℚ) (j : ℕ) :
    degreeWeight (seedSupportWeight r) j =
      (Nat.choose 3 j : ℚ) * r ^ 4 * (r * r) ^ j * (1 - r * r) ^ (3 - j) := by
  unfold degreeWeight
  rw [Finset.sum_congr rfl (fun J hJ => by
    rw [seedSupportWeight, (Finset.mem_powersetCard.mp hJ).2])]
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem supportStep_degree (s : Weights) (n j : ℕ) (K : Finset (Fin 3)) :
    (∑ J ∈ (Finset.univ : Finset (Fin 3)).powersetCard j, supportStep s K J) =
      survivalMass s n K.card j := by
  classical
  rw [survivalMass_eq]
  by_cases hk : 2 ≤ K.card
  · simp only [supportStep, hk, true_and, ite_true, ← Finset.sum_filter]
    have hSets : ((Finset.univ : Finset (Fin 3)).powersetCard j).filter (fun J => J ⊆ K) =
        K.powersetCard j := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact and_comm
    rw [hSets]
    rw [Finset.sum_congr rfl (fun J hJ => by rw [(Finset.mem_powersetCard.mp hJ).2])]
    simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    ring
  · simp [supportStep, hk]

theorem degreeWeight_next (s : Weights) (m : Finset (Fin 3) → ℚ) (n j : ℕ) :
    degreeWeight (nextSupportWeights s m) j =
      degreeWeight m 2 * survivalMass s n 2 j + degreeWeight m 3 * survivalMass s n 3 j := by
  unfold degreeWeight nextSupportWeights
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, supportStep_degree s n j]
  rw [sum_by_degree m (fun k => survivalMass s n k j)]
  simp [Fin.sum_univ_succ, survivalMass_eq, degreeWeight]

noncomputable def supportOrbit : ℕ → Finset (Fin 3) → ℚ
  | 0 => seedSupportWeight (15 / 16)
  | r + 1 => nextSupportWeights (exactWeights r) (supportOrbit r)

theorem exact_degreeWeights (r : ℕ) :
    let x := LeafCost.ExactState.run r
    degreeWeight (supportOrbit r) 0 = x.x0 ∧ degreeWeight (supportOrbit r) 1 = x.x1 ∧
      degreeWeight (supportOrbit r) 2 = x.x2 ∧ degreeWeight (supportOrbit r) 3 = x.x3 := by
  induction r with
  | zero =>
    norm_num [supportOrbit, seed_degreeWeight, Nat.choose, LeafCost.ExactState.run,
      LeafCost.ExactState.initial]
  | succ r ih =>
    obtain ⟨_, _, h2, h3⟩ := ih
    have ⟨h0, h1, h2', h3'⟩ := exact_root_degrees r 0
    simp only [supportOrbit, degreeWeight_next _ _ 0, h2, h3]
    exact ⟨h0.symm, h1.symm, h2'.symm, h3'.symm⟩

end CubicLeafRule.DegreeLaw
