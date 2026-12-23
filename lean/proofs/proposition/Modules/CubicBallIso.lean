import CubicBallDegrees
import Mathlib.Data.Fintype.EquivFin

namespace CubicLeafRule

open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {root : V} {otherRoot : W} {r : ℕ}

/-- Vertices on the outer sphere need no degree assumption. -/
def CubicInterior (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (root : V) (r : ℕ) : Prop :=
  ∀ v, G.edist root v < r → G.degree v = 3

private abbrev Layer (G : SimpleGraph V) (root : V) (r d : ℕ) :=
  {v : closedBall G root r // G.dist root v.val = d}

private abbrev Fiber {d : ℕ} (u : Layer G root r d) :=
  {v : Layer G root r (d + 1) // G.Adj u.val.val v.val.val}

private theorem ball_depth_le (u : closedBall G root r) : G.dist root u.val ≤ r :=
  Nat.cast_le.mp (G.natCast_dist_le_edist.trans u.property)

private theorem layer_edist {d : ℕ} (u : Layer G root r d) : G.edist root u.val.val = d := by
  have hReach : G.Reachable root u.val.val :=
    reachable_of_edist_ne_top (u.val.property.trans_lt (ENat.natCast_lt_top r)).ne
  rw [← hReach.coe_dist_eq_edist, u.property]

private theorem parent_exists {d : ℕ} (v : Layer G root r (d + 1)) :
    ∃ u : Layer G root r d, G.Adj u.val.val v.val.val := by
  have hNe : root ≠ v.val.val := by
    intro h
    have hzero := layer_edist v
    rw [← h, edist_self] at hzero
    exact (by omega : d + 1 ≠ 0) (Nat.cast_eq_zero.mp hzero.symm)
  obtain ⟨w, hAdj, hDepth⟩ := exists_nearer_neighbor v.val.property hNe
  have hD : G.dist root w = d := by have := v.property; omega
  have hReach : G.Reachable root v.val.val :=
    reachable_of_edist_ne_top (v.val.property.trans_lt (ENat.natCast_lt_top r)).ne
  have hwReach := hReach.trans hAdj.reachable
  have hw : w ∈ closedBall G root r := by
    change G.edist root w ≤ r
    rw [← hwReach.coe_dist_eq_edist, hD]
    exact Nat.cast_le.mpr (by have := ball_depth_le v.val; have := v.property; omega)
  exact ⟨⟨⟨w, hw⟩, hD⟩, hAdj.symm⟩

private noncomputable def parent {d : ℕ} (v : Layer G root r (d + 1)) : Layer G root r d :=
  (parent_exists v).choose

private theorem parent_adj {d : ℕ} (v : Layer G root r (d + 1)) :
    G.Adj (parent v).val.val v.val.val := (parent_exists v).choose_spec

private theorem adj_iff_parent {d : ℕ} (hGirth : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth)
    (u : Layer G root r d) (v : Layer G root r (d + 1)) :
    G.Adj u.val.val v.val.val ↔ parent v = u := by
  constructor
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    exact nearer_neighbors_eq hGirth v.val.property (parent_adj v).symm h.symm
      (by rw [(parent v).property, v.property]) (by rw [u.property, v.property])
  · intro h
    exact h ▸ parent_adj v

private noncomputable def splitLayer {d : ℕ} (hGirth : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth) :
    Layer G root r (d + 1) ≃ Σ u : Layer G root r d, Fiber u where
  toFun v := ⟨parent v, ⟨v, parent_adj v⟩⟩
  invFun u := u.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨u, v, hu⟩
    have h : parent v = u := (adj_iff_parent hGirth u v).mp hu
    subst u
    rfl

private theorem layer_interior {d : ℕ} (hd : d + 1 ≤ r) (u : Layer G root r d) :
    G.edist root u.val.val < r := by
  rw [layer_edist u]
  exact Nat.cast_lt.mpr (by omega)

private def childFiber {d : ℕ} (hd : d + 1 ≤ r) (u : Layer G root r d) :
    Fiber u ≃ children G root u.val.val where
  toFun v := ⟨v.val.val.val, v.property, by rw [v.val.property, u.property]⟩
  invFun v :=
    let hBall := neighbor_in_ball (layer_interior hd u) v.property.1
    ⟨⟨⟨v.val, hBall⟩, v.property.2.trans (by rw [u.property])⟩, v.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem fiber_card [Fintype V] [DecidableRel G.Adj]
    (hCubic : CubicInterior G root r) (hGirth : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth)
    {d : ℕ} (hd : d + 1 ≤ r) (u : Layer G root r d) :
    Nat.card (Fiber u) = if d = 0 then 3 else 2 := by
  rw [Nat.card_congr (childFiber hd u), Nat.card_coe_set_eq]
  have hDegree := hCubic u.val.val (layer_interior hd u)
  by_cases h : d = 0
  · have hu : root = u.val.val := edist_eq_zero_iff.mp (by rw [layer_edist u, h, Nat.cast_zero])
    rw [ite_eq_left h, ← hu]
    exact children_root_card_of_degree (hu ▸ hDegree)
  · rw [ite_eq_right h]
    refine children_nonroot_card_of_degree hDegree hGirth (layer_interior hd u) ?_
    intro hu
    have hz := layer_edist u
    rw [← hu, edist_self] at hz
    exact h (Nat.cast_eq_zero.mp hz.symm)

private def zeroLayer (G : SimpleGraph V) (root : V) (r : ℕ) : Layer G root r 0 :=
  ⟨⟨root, by simp [closedBall]⟩, dist_self⟩

private theorem zeroLayer_eq (v : Layer G root r 0) : zeroLayer G root r = v := by
  apply Subtype.ext
  apply Subtype.ext
  change root = v.val.val
  exact edist_eq_zero_iff.mp (by simpa only [Nat.cast_zero] using layer_edist v)

private def zeroLayerEquiv (G : SimpleGraph V) (H : SimpleGraph W) (root : V) (otherRoot : W) (r : ℕ) :
    Layer G root r 0 ≃ Layer H otherRoot r 0 where
  toFun _ := zeroLayer H otherRoot r
  invFun _ := zeroLayer G root r
  left_inv := zeroLayer_eq
  right_inv := zeroLayer_eq

private noncomputable def fiberEquiv [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGC : CubicInterior G root r) (hHC : CubicInterior H otherRoot r)
    (hGG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hHG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ H.egirth)
    {d : ℕ} (hd : d + 1 ≤ r) (u : Layer G root r d) (v : Layer H otherRoot r d) :
    Fiber u ≃ Fiber v := by
  letI := Fintype.ofFinite (Fiber u)
  letI := Fintype.ofFinite (Fiber v)
  apply Fintype.equivOfCardEq
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    fiber_card hGC hGG hd u, fiber_card hHC hHG hd v]

variable [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]

private noncomputable def layerEquiv
    (hGC : CubicInterior G root r) (hHC : CubicInterior H otherRoot r)
    (hGG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hHG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ H.egirth) :
    (d : ℕ) → d ≤ r → Layer G root r d ≃ Layer H otherRoot r d
  | 0, _ => zeroLayerEquiv G H root otherRoot r
  | d + 1, hd =>
    let e := layerEquiv hGC hHC hGG hHG d (Nat.le_of_succ_le hd)
    (splitLayer hGG).trans <|
      (Equiv.sigmaCongr e (fun u => fiberEquiv hGC hHC hGG hHG hd u (e u))).trans (splitLayer hHG).symm

private theorem layerEquiv_parent
    (hGC : CubicInterior G root r) (hHC : CubicInterior H otherRoot r)
    (hGG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hHG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ H.egirth)
    {d : ℕ} (hd : d + 1 ≤ r) (v : Layer G root r (d + 1)) :
    parent (layerEquiv (otherRoot := otherRoot) hGC hHC hGG hHG (d + 1) hd v) =
      layerEquiv (otherRoot := otherRoot) hGC hHC hGG hHG d (Nat.le_of_succ_le hd) (parent v) := by
  let e : Layer G root r d ≃ Layer H otherRoot r d :=
    layerEquiv hGC hHC hGG hHG d (Nat.le_of_succ_le hd)
  let s := Equiv.sigmaCongr e (fun u => fiberEquiv hGC hHC hGG hHG hd u (e u))
  change ((splitLayer hHG) ((splitLayer hHG).symm (s ((splitLayer hGG) v)))).1 = e (parent v)
  simp only [Equiv.apply_symm_apply]
  rfl

private theorem layerEquiv_adj
    (hGC : CubicInterior G root r) (hHC : CubicInterior H otherRoot r)
    (hGG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hHG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ H.egirth)
    {d k : ℕ} (hd : d ≤ r) (hk : k ≤ r) (u : Layer G root r d) (v : Layer G root r k) :
    H.Adj (layerEquiv hGC hHC hGG hHG d hd u : Layer H otherRoot r d).val.val
      (layerEquiv hGC hHC hGG hHG k hk v : Layer H otherRoot r k).val.val ↔ G.Adj u.val.val v.val.val := by
  let e : (d : ℕ) → d ≤ r → Layer G root r d ≃ Layer H otherRoot r d :=
    layerEquiv hGC hHC hGG hHG
  have hStep {n : ℕ} (hn : n + 1 ≤ r) (x : Layer G root r n) (y : Layer G root r (n + 1)) :
      H.Adj (e n (Nat.le_of_succ_le hn) x).val.val (e (n + 1) hn y).val.val ↔ G.Adj x.val.val y.val.val := by
    rw [adj_iff_parent hHG, adj_iff_parent hGG]
    change parent (layerEquiv (otherRoot := otherRoot) hGC hHC hGG hHG (n + 1) hn y) =
      e n (Nat.le_of_succ_le hn) x ↔ parent y = x
    rw [layerEquiv_parent]
    exact (e n (Nat.le_of_succ_le hn)).injective.eq_iff
  have hForward : d + 1 = k →
      (H.Adj (e d hd u).val.val (e k hk v).val.val ↔ G.Adj u.val.val v.val.val) := by
    intro he
    subst k
    exact hStep hk u v
  have hBackward : k + 1 = d →
      (H.Adj (e d hd u).val.val (e k hk v).val.val ↔ G.Adj u.val.val v.val.val) := by
    intro he
    subst d
    exact ⟨fun h => ((hStep hd v u).mp h.symm).symm, fun h => ((hStep hd v u).mpr h.symm).symm⟩
  constructor
  · intro ha
    rcases adjacent_depths hHG (e d hd u).val.property (e k hk v).val.property ha with h | h
    · exact (hForward (by simpa only [(e d hd u).property, (e k hk v).property] using h)).mp ha
    · exact (hBackward (by simpa only [(e d hd u).property, (e k hk v).property] using h)).mp ha
  · intro ha
    rcases adjacent_depths hGG u.val.property v.val.property ha with h | h
    · exact (hForward (by simpa only [u.property, v.property] using h)).mpr ha
    · exact (hBackward (by simpa only [u.property, v.property] using h)).mpr ha

private noncomputable def ballLayers (G : SimpleGraph V) (root : V) (r : ℕ) :
    closedBall G root r ≃ Σ d : Fin (r + 1), Layer G root r d.val where
  toFun v := ⟨⟨G.dist root v.val, Nat.lt_succ_of_le (ball_depth_le v)⟩, ⟨v, rfl⟩⟩
  invFun v := v.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨d, hd⟩, v, hv⟩
    change G.dist root v.val = d at hv
    subst d
    rfl

private noncomputable def ballEquiv
    (hGC : CubicInterior G root r) (hHC : CubicInterior H otherRoot r)
    (hGG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hHG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ H.egirth) :
    closedBall G root r ≃ closedBall H otherRoot r :=
  (ballLayers G root r).trans <|
    (Equiv.sigmaCongrRight (fun d : Fin (r + 1) =>
      layerEquiv hGC hHC hGG hHG d.val (Nat.le_of_lt_succ d.isLt))).trans
      (ballLayers H otherRoot r).symm

/-- For girth at least 2r+2 and degree three at interior vertices,
the closed radius-r balls have the same rooted graph structure. -/
noncomputable def cubicInteriorBallIso
    (hGC : CubicInterior G root r) (hHC : CubicInterior H otherRoot r)
    (hGG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hHG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ H.egirth) :
    G.induce (closedBall G root r) ≃g H.induce (closedBall H otherRoot r) :=
  ⟨ballEquiv hGC hHC hGG hHG, fun {u v} =>
    layerEquiv_adj hGC hHC hGG hHG (ball_depth_le u) (ball_depth_le v) ⟨u, rfl⟩ ⟨v, rfl⟩⟩

theorem cubicInteriorBallIso_root
    (hGC : CubicInterior G root r) (hHC : CubicInterior H otherRoot r)
    (hGG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hHG : ((2 * r + 2 : ℕ) : ℕ∞) ≤ H.egirth) :
    (cubicInteriorBallIso (root := root) (otherRoot := otherRoot) hGC hHC hGG hHG
      ⟨root, by simp [closedBall]⟩).val = otherRoot := by
  let u : closedBall G root r := ⟨root, by simp [closedBall]⟩
  let v := cubicInteriorBallIso (root := root) (otherRoot := otherRoot) hGC hHC hGG hHG u
  have hDepth : H.dist otherRoot v.val = G.dist root u.val :=
    (layerEquiv (root := root) (otherRoot := otherRoot) hGC hHC hGG hHG
      (G.dist root u.val) (ball_depth_le u) ⟨u, rfl⟩).property
  have hReach : H.Reachable otherRoot v.val :=
    reachable_of_edist_ne_top (v.property.trans_lt (ENat.natCast_lt_top r)).ne
  have hZero : H.edist otherRoot v.val = 0 := by
    rw [← hReach.coe_dist_eq_edist, hDepth]
    simp [u]
  exact (edist_eq_zero_iff.mp hZero).symm

end CubicLeafRule
