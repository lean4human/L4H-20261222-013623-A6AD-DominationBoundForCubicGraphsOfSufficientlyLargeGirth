import CubicLeafRule
import LeafRuleBall

namespace CubicLeafRule

open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem mapped_neighbor (f : V ↪ W) (v : V) (w : W) :
    (G.map f).Adj (f v) w ↔ ∃ u, G.Adj v u ∧ f u = w := by
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨v', u, h, hv, hu⟩
    exact ⟨u, f.injective hv ▸ h, hu⟩
  · rintro ⟨u, h, hu⟩
    exact ⟨v, u, h, rfl, hu⟩

private theorem preimage_closed (f : V ↪ W) (S : Set W) :
    f ⁻¹' closedNeighborhood (G.map f) S = closedNeighborhood G (f ⁻¹' S) := by
  ext v
  change (f v ∈ S ∨ ∃ w ∈ S, (G.map f).Adj (f v) w) ↔
    (f v ∈ S ∨ ∃ u, f u ∈ S ∧ G.Adj v u)
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨u, hu, rfl⟩ := (mapped_neighbor f v w).mp h
    exact ⟨u, hw, hu⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨f u, hu, map_adj_apply.mpr h⟩

private theorem mapped_unique_neighbor (f : V ↪ W) (S : Set W) (v : V) :
    (∃! w, (G.map f).Adj (f v) w ∧ w ∈ S) ↔ ∃! u, G.Adj v u ∧ f u ∈ S := by
  constructor
  · rintro ⟨w, ⟨hAdj, hw⟩, hUnique⟩
    obtain ⟨u, hu, rfl⟩ := (mapped_neighbor f v w).mp hAdj
    exact ⟨u, ⟨hu, hw⟩, fun t ht => f.injective (hUnique (f t) ⟨map_adj_apply.mpr ht.1, ht.2⟩)⟩
  · rintro ⟨u, ⟨hAdj, hu⟩, hUnique⟩
    refine ⟨f u, ⟨map_adj_apply.mpr hAdj, hu⟩, ?_⟩
    rintro w ⟨hw, hwS⟩
    obtain ⟨t, ht, rfl⟩ := (mapped_neighbor f v w).mp hw
    exact congrArg f (hUnique t ⟨ht, hwS⟩)

private theorem preimage_chosen (f : V ↪ W) (S : Set W) :
    f ⁻¹' chosen (G.map f) S = chosen G (f ⁻¹' S) := by
  ext v
  change (f v ∈ S ∧
    (¬ (∃ w, (G.map f).Adj (f v) w ∧ w ∈ S) ∨
      ∃ w, ((G.map f).Adj (f v) w ∧ w ∈ S) ∧ ∃! t, (G.map f).Adj w t ∧ t ∈ S)) ↔
      (f v ∈ S ∧
    (¬ (∃ u, G.Adj v u ∧ f u ∈ S) ∨
      ∃ u, (G.Adj v u ∧ f u ∈ S) ∧ ∃! t, G.Adj u t ∧ f t ∈ S))
  refine and_congr Iff.rfl (or_congr (not_congr ?_) ?_)
  · constructor
    · rintro ⟨w, hw, hm⟩
      obtain ⟨u, hu, rfl⟩ := (mapped_neighbor f v w).mp hw
      exact ⟨u, hu, hm⟩
    · rintro ⟨u, hu, hm⟩
      exact ⟨f u, map_adj_apply.mpr hu, hm⟩
  · constructor
    · rintro ⟨w, ⟨hw, hm⟩, hLeaf⟩
      obtain ⟨u, hu, rfl⟩ := (mapped_neighbor f v w).mp hw
      exact ⟨u, ⟨hu, hm⟩, (mapped_unique_neighbor f S u).mp hLeaf⟩
    · rintro ⟨u, ⟨hu, hm⟩, hLeaf⟩
      exact ⟨f u, ⟨map_adj_apply.mpr hu, hm⟩, (mapped_unique_neighbor f S u).mpr hLeaf⟩

private theorem preimage_remaining (f : V ↪ W) (S : Set W) (t : ℕ) :
    f ⁻¹' remaining (G.map f) S t = remaining G (f ⁻¹' S) t := by
  induction t with
  | zero => rw [remaining, remaining, Set.preimage_compl, preimage_closed]
  | succ t ih =>
    simp only [remaining, Set.preimage_sdiff, preimage_closed, preimage_chosen, ih]

/-- Mapping a graph injectively adds only isolated vertices outside the image.
They do not change any decision for a vertex in the image. -/
theorem preimage_leafRule (f : V ↪ W) (S : Set W) (t : ℕ) :
    f ⁻¹' leafRule (G.map f) S t = leafRule G (f ⁻¹' S) t := by
  have hEarlier (j : ℕ) :
      f ⁻¹' chosen (G.map f) (remaining (G.map f) S j) = chosen G (remaining G (f ⁻¹' S) j) := by
    rw [preimage_chosen, preimage_remaining]
  have hSelected : f ⁻¹' selectedBefore (G.map f) S t = selectedBefore G (f ⁻¹' S) t := by
    ext v
    change (f v ∈ S ∨ ∃ j < t, v ∈ f ⁻¹' chosen (G.map f) (remaining (G.map f) S j)) ↔
      (f v ∈ S ∨ ∃ j < t, v ∈ chosen G (remaining G (f ⁻¹' S) j))
    simp only [hEarlier]
  simp only [leafRule, Set.preimage_union, preimage_remaining, hSelected]

theorem leafRule_iso (e : G ≃g H) (S : Set W) (t : ℕ) :
    e ⁻¹' leafRule H S t = leafRule G (e ⁻¹' S) t := by
  have hMap : G.map (e : V → W) = H := by
    ext u v
    obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨v, rfl⟩ := e.surjective v
    exact (map_adj_apply (f := e.toEquiv.toEmbedding) (a := u) (b := v)).trans e.map_adj_iff.symm
  have hFun : (⇑e.toEquiv.toEmbedding : V → W) = (e : V → W) := rfl
  simpa only [hMap, hFun] using (preimage_leafRule (G := G) e.toEquiv.toEmbedding S t)

theorem neighbor_in_ball {root u v : V} {radius : ℕ}
    (h : G.edist root u < radius) (ha : G.Adj u v) : v ∈ closedBall G root radius := by
  change G.edist root v ≤ radius
  have hDist := G.edist_triangle (u := root) (v := u) (w := v)
  rw [edist_eq_one_iff_adj.mpr ha] at hDist
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (h.trans (ENat.natCast_lt_top radius)).ne
  rw [← hd] at h hDist
  have h' : d < radius := Nat.cast_lt.mp h
  apply hDist.trans
  exact_mod_cast (Nat.succ_le_of_lt h')

/-- The rule at the root is unchanged after restricting the graph to its
induced closed radius-(1+3t) ball. -/
theorem leafRule_on_ball (G : SimpleGraph V) (S : Set V) (root : V) (t : ℕ) :
    root ∈ leafRule G S t ↔
      ⟨root, by simp [closedBall]⟩ ∈
        leafRule (G.induce (closedBall G root (1 + 3 * t))) (Subtype.val ⁻¹' S) t := by
  let B := closedBall G root (1 + 3 * t)
  let rootB : B := ⟨root, by simp [B, closedBall]⟩
  let f : B ↪ V := Function.Embedding.subtype _
  let K := (G.induce B).map f
  have hAgreement : Agreement G K root (1 + 3 * t) S S := by
    refine ⟨fun _ _ => Iff.rfl, ?_⟩
    intro u hu v
    constructor
    · intro ha
      exact (SimpleGraph.map_adj f (G.induce B) u v).mpr
        ⟨⟨u, hu.le⟩, ⟨v, neighbor_in_ball hu ha⟩, ha, rfl, rfl⟩
    · intro ha
      obtain ⟨u', v', ha', rfl, rfl⟩ := (SimpleGraph.map_adj f (G.induce B) u v).mp ha
      exact ha'
  have hMap : root ∈ leafRule K S t ↔ rootB ∈ leafRule (G.induce B) (Subtype.val ⁻¹' S) t :=
    Set.ext_iff.mp (preimage_leafRule f S t) rootB
  exact (leafRule_local t hAgreement).trans hMap

/-- A rooted isomorphism of the prescribed balls transports the output bit
at the roots when the seed labels agree under the isomorphism. -/
theorem leafRule_rooted_iso (root : V) (otherRoot : W) (t : ℕ) (S : Set V) (T : Set W)
    (e : G.induce (closedBall G root (1 + 3 * t)) ≃g H.induce (closedBall H otherRoot (1 + 3 * t)))
    (hRoot : (e ⟨root, by simp [closedBall]⟩).val = otherRoot)
    (hSeeds : ∀ v, v.val ∈ S ↔ (e v).val ∈ T) :
    root ∈ leafRule G S t ↔ otherRoot ∈ leafRule H T t := by
  rw [leafRule_on_ball G S root t, leafRule_on_ball H T otherRoot t]
  have hSeedSets : Subtype.val ⁻¹' S = e ⁻¹' (Subtype.val ⁻¹' T) := Set.ext hSeeds
  rw [hSeedSets, ← leafRule_iso e (Subtype.val ⁻¹' T) t]
  have hRoot' : e ⟨root, by simp [closedBall]⟩ = ⟨otherRoot, by simp [closedBall]⟩ :=
    Subtype.ext hRoot
  simp only [Set.mem_preimage, hRoot']

end CubicLeafRule
