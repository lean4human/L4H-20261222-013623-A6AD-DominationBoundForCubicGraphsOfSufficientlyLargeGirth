import CubicLeafRule

namespace CubicLeafRule

open SimpleGraph
open Finset
open scoped BigOperators

variable {V Ω : Type}

open Classical in
/-- In a nonempty uniform sample space, pointwise bounds on the output
marginals imply the required domination bound for some outcome. -/
theorem exists_small_outcome [Fintype V] [Fintype Ω] [Nonempty Ω]
    (G : SimpleGraph V) (seeds : Ω → Set V) (rounds : ℕ) (numerator denominator : ℕ)
    (hMarginal : ∀ v : V, denominator *
      ((univ : Finset Ω).filter fun ω => v ∈ leafRule G (seeds ω) rounds).card ≤
      numerator * Fintype.card Ω) :
    ∃ D : Finset V, (∀ v : V, v ∉ D → ∃ u ∈ D, G.Adj v u) ∧
      denominator * D.card ≤ numerator * Fintype.card V := by
  classical
  let D (ω : Ω) := (univ : Finset V).filter fun v => v ∈ leafRule G (seeds ω) rounds
  let C (v : V) := (univ : Finset Ω).filter fun ω => v ∈ leafRule G (seeds ω) rounds
  have hCount : (∑ ω : Ω, (D ω).card) = ∑ v : V, (C v).card := by
    simp only [D, C, Finset.card_filter]
    exact Finset.sum_comm
  have hTotal : (∑ ω : Ω, denominator * (D ω).card) ≤
      ∑ _ : Ω, numerator * Fintype.card V := by
    calc
      (∑ ω : Ω, denominator * (D ω).card) = denominator * ∑ ω : Ω, (D ω).card :=
        (Finset.mul_sum ..).symm
      _ = denominator * ∑ v : V, (C v).card := congrArg (denominator * ·) hCount
      _ = ∑ v : V, denominator * (C v).card := Finset.mul_sum ..
      _ ≤ ∑ _ : V, numerator * Fintype.card Ω := Finset.sum_le_sum (fun v _ => hMarginal v)
      _ = ∑ _ : Ω, numerator * Fintype.card V := by simp [Nat.mul_comm, Nat.mul_left_comm]
  obtain ⟨ω, _, hω⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hTotal
  refine ⟨D ω, ?_, hω⟩
  intro v hv
  have hv' : v ∉ leafRule G (seeds ω) rounds := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
  obtain ⟨u, hu, hAdj⟩ := leafRule_dominates G (seeds ω) rounds v hv'
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, hAdj⟩

private def oneInSixteen (bits : V → Fin 16) : Set V := {v | bits v = 0}

open Classical in
/-- The remaining probability obligation for the proposed 20-round rule.
The hypothesis is an integer bound on the marginal count of each vertex. -/
theorem target_of_twenty_round_marginals
    (hLocal : ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → (124 : ℕ∞) ≤ G.egirth → ∀ v : W,
      10000 * ((univ : Finset (W → Fin 16)).filter fun bits =>
        v ∈ leafRule G (oneInSixteen bits) 20).card ≤ 2999 * Fintype.card (W → Fin 16)) :
    cubicDominationStatement := by
  refine ⟨124, ?_⟩
  intro W _ G _ hRegular hGirth
  exact exists_small_outcome G oneInSixteen 20 2999 10000 (hLocal W G hRegular hGirth)

end CubicLeafRule
