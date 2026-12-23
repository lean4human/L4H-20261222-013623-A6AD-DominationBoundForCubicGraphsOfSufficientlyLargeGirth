import LeafRuleTransfer
import Mathlib.Data.Set.Card

namespace CubicLeafRule

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {root u : V} {r : ℕ}

def children (G : SimpleGraph V) (root u : V) : Set V :=
  {v | G.Adj u v ∧ G.dist root v = G.dist root u + 1}

theorem exists_nearer_neighbor (hu : u ∈ closedBall G root r) (hNe : root ≠ u) :
    ∃ v, G.Adj u v ∧ G.dist root v + 1 = G.dist root u := by
  classical
  have hReach : G.Reachable root u :=
    reachable_of_edist_ne_top (hu.trans_lt (ENat.natCast_lt_top r)).ne
  obtain ⟨p, hp⟩ := hReach.exists_walk_length_eq_dist
  have hNon : ¬ p.Nil := Walk.not_nil_of_ne hNe
  let v := p.penultimate
  have hAdj : G.Adj v u := p.adj_penultimate hNon
  have hVReach : G.Reachable root v := p.dropLast.reachable
  have hUdist : G.dist root u ≤ G.dist root v + 1 := by
    have h := G.edist_triangle (u := root) (v := v) (w := u)
    rw [edist_eq_one_iff_adj.mpr hAdj, ← hVReach.coe_dist_eq_edist, ← hReach.coe_dist_eq_edist,
      ← Nat.cast_one, ← Nat.cast_add] at h
    exact Nat.cast_le.mp h
  have hvDist := G.dist_le p.dropLast
  have hDrop := p.length_dropLast
  have hPositive := Walk.not_nil_iff_lt_length.mp hNon
  change G.dist root v ≤ p.dropLast.length at hvDist
  exact ⟨v, hAdj.symm, by omega⟩

theorem children_root_card_of_degree [Fintype V] [DecidableRel G.Adj]
    (hDegree : G.degree root = 3) :
    (children G root root).ncard = 3 := by
  have hEq : children G root root = G.neighborSet root := by
    ext v
    change (G.Adj root v ∧ G.dist root v = G.dist root root + 1) ↔ G.Adj root v
    rw [dist_self, Nat.zero_add]
    exact ⟨And.left, fun h => ⟨h, dist_eq_one_iff_adj.mpr h⟩⟩
  rw [hEq, ncard_neighborSet, hDegree]

theorem children_root_card [Fintype V] [DecidableRel G.Adj]
    (hCubic : G.IsRegularOfDegree 3) :
    (children G root root).ncard = 3 := children_root_card_of_degree (hCubic root)

/-- Every nonroot interior vertex of the cubic ball has two children.
Its third neighbor is the unique predecessor on the path to the root. -/
theorem children_nonroot_card_of_degree [Fintype V] [DecidableRel G.Adj]
    (hDegree : G.degree u = 3) (hGirth : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth)
    (hInt : G.edist root u < r) (hNe : root ≠ u) :
    (children G root u).ncard = 2 := by
  obtain ⟨p, hAdj, hDepth⟩ := exists_nearer_neighbor hInt.le hNe
  have hEq : children G root u = G.neighborSet u \ {p} := by
    ext x
    change (G.Adj u x ∧ G.dist root x = G.dist root u + 1) ↔ G.Adj u x ∧ x ≠ p
    constructor
    · rintro ⟨ha, hd⟩
      refine ⟨ha, ?_⟩
      rintro rfl
      omega
    · rintro ⟨ha, hn⟩
      refine ⟨ha, ?_⟩
      rcases adjacent_depths hGirth hInt.le (neighbor_in_ball hInt ha) ha with hd | hd
      · exact hd.symm
      · exact (hn (nearer_neighbors_eq hGirth hInt.le ha hAdj hd hDepth)).elim
  have hp : p ∈ G.neighborSet u := hAdj
  rw [hEq, Set.ncard_sdiff_singleton_of_mem hp, ncard_neighborSet, hDegree]

theorem children_nonroot_card [Fintype V] [DecidableRel G.Adj]
    (hCubic : G.IsRegularOfDegree 3) (hGirth : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth)
    (hInt : G.edist root u < r) (hNe : root ≠ u) :
    (children G root u).ncard = 2 :=
  children_nonroot_card_of_degree (hCubic u) hGirth hInt hNe

end CubicLeafRule
