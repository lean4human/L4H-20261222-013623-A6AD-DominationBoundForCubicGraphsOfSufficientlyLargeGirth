import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Girth

def cubicDominationStatement : Prop :=
  ∃ g : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ↑g ≤ G.egirth →
    ∃ D : Finset V, (∀ v : V, v ∉ D → ∃ u ∈ D, G.Adj v u) ∧
      10000 * D.card ≤ 2999 * Fintype.card V
