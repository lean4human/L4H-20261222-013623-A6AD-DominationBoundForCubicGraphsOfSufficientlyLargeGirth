import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

namespace CubicLeafRule

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {root u v w : V} {r : ℕ}

def closedBall (G : SimpleGraph V) (root : V) (r : ℕ) : Set V :=
  {u | G.edist root u ≤ r}

private theorem reachable_in_ball (h : u ∈ closedBall G root r) : G.Reachable root u :=
  reachable_of_edist_ne_top (h.trans_lt (ENat.natCast_lt_top r)).ne

private theorem depth_le (h : u ∈ closedBall G root r) : G.dist root u ≤ r := by
  change G.edist root u ≤ r at h
  rw [← (reachable_in_ball (G := G) (root := root) (r := r) h).coe_dist_eq_edist] at h
  exact Nat.cast_le.mp h

private theorem short_paths_eq {p q : G.Walk root u} (hp : p.IsPath) (hq : q.IsPath)
    (hShort : ((p.length + q.length : ℕ) : ℕ∞) < G.egirth) : p = q := by
  by_contra hNe
  obtain ⟨_, _, _, c, hc, hLength⟩ := hp.exists_isCycle_length_le_add_of_ne hq hNe
  exact (not_le_of_gt hShort) (hc.egirth_le_length.trans (Nat.cast_le.mpr hLength))

private theorem concat_or_concat_reverse (hGirth : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth)
    {p : G.Walk root u} {q : G.Walk root v} (hp : p.IsPath) (hq : q.IsPath)
    (hplen : p.length ≤ r) (hqlen : q.length ≤ r) (e : G.Adj u v) :
    p.concat e = q ∨ q.concat e.symm = p := by
  classical
  have hLength {a b : ℕ} (h : a + b ≤ 2 * r + 1) :
      ((a + b : ℕ) : ℕ∞) < G.egirth :=
    (Nat.cast_lt.mpr (by omega : a + b < 2 * r + 2)).trans_le hGirth
  by_cases hv : v ∈ p.support
  · by_cases hu : u ∈ q.support
    · have hpref : p.takeUntil v hv = q := short_paths_eq (hp.takeUntil hv) hq
        (hLength (by have := p.length_takeUntil_le_length hv; omega))
      have hqref : q.takeUntil u hu = p := short_paths_eq (hq.takeUntil hu) hp
        (hLength (by have := q.length_takeUntil_le_length hu; omega))
      have h1 := Walk.length_takeUntil_lt_length hv e.ne.symm
      have h2 := Walk.length_takeUntil_lt_length hu e.ne
      rw [hpref] at h1
      rw [hqref] at h2
      exact (Nat.lt_asymm h1 h2).elim
    · exact Or.inr (short_paths_eq (hq.concat hu e.symm) hp
        (hLength (by rw [q.length_concat]; omega)))
  · exact Or.inl (short_paths_eq (hp.concat hv e) hq
      (hLength (by rw [p.length_concat]; omega)))

theorem adjacent_depths (hGirth : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth)
    (hu : u ∈ closedBall G root r) (hv : v ∈ closedBall G root r) (e : G.Adj u v) :
    G.dist root u + 1 = G.dist root v ∨ G.dist root v + 1 = G.dist root u := by
  obtain ⟨p, hp, hpLen⟩ := (reachable_in_ball hu).exists_path_of_dist
  obtain ⟨q, hq, hqLen⟩ := (reachable_in_ball hv).exists_path_of_dist
  rcases concat_or_concat_reverse hGirth hp hq (hpLen.trans_le (depth_le hu))
      (hqLen.trans_le (depth_le hv)) e with h | h
  · left
    simpa only [p.length_concat, hpLen, hqLen] using congrArg Walk.length h
  · right
    simpa only [q.length_concat, hpLen, hqLen] using congrArg Walk.length h

theorem nearer_neighbors_eq (hGirth : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth)
    (hu : u ∈ closedBall G root r) (ev : G.Adj u v) (ew : G.Adj u w)
    (hvDepth : G.dist root v + 1 = G.dist root u) (hwDepth : G.dist root w + 1 = G.dist root u) : v = w := by
  have huReach := reachable_in_ball hu
  obtain ⟨p, hpLen⟩ := (huReach.trans ev.reachable).exists_walk_length_eq_dist
  obtain ⟨q, hqLen⟩ := (huReach.trans ew.reachable).exists_walk_length_eq_dist
  have hpu : (p.concat ev.symm).length = G.dist root u := by rw [p.length_concat, hpLen, hvDepth]
  have hqu : (q.concat ew.symm).length = G.dist root u := by rw [q.length_concat, hqLen, hwDepth]
  have hEq := short_paths_eq ((p.concat ev.symm).isPath_of_length_eq_dist hpu)
    ((q.concat ew.symm).isPath_of_length_eq_dist hqu)
    (by
      rw [hpu, hqu]
      have huDepth := depth_le hu
      exact (Nat.cast_lt.mpr (by omega : G.dist root u + G.dist root u < 2 * r + 2)).trans_le hGirth)
  exact (Walk.concat_inj hEq).choose

private theorem connected_ball (G : SimpleGraph V) (root : V) (r : ℕ) :
    (G.induce (closedBall G root r)).Connected := by
  classical
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨root, by simp [closedBall]⟩, fun v => ?_⟩
  have hr := reachable_in_ball v.property
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
  have hSupport (u : V) (hu : u ∈ p.support) : u ∈ closedBall G root r := by
    calc
      G.edist root u ≤ (p.takeUntil u hu).length := (p.takeUntil u hu).edist_le
      _ ≤ p.length := Nat.cast_le.mpr (p.length_takeUntil_le_length hu)
      _ = G.edist root v.val := hp
      _ ≤ r := v.property
  exact (p.induce (closedBall G root r) hSupport).reachable

/-- Girth at least 2r+2 makes the induced closed radius-r ball a tree. -/
theorem ball_isTree (G : SimpleGraph V) (root : V) (r : ℕ)
    (hGirth : ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.egirth) :
    (G.induce (closedBall G root r)).IsTree := by
  classical
  refine ⟨connected_ball G root r, ?_⟩
  intro u p hp
  let depth (v : closedBall G root r) := G.dist root v.val
  obtain ⟨v, hv, hMax⟩ := Finset.exists_max_image p.support.toFinset depth
    ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
  have hvList := List.mem_toFinset.mp hv
  let q := p.rotate v hvList
  have hq : q.IsCycle := hp.rotate hvList
  have hNotNil : ¬ q.Nil := hq.not_nil
  have e₁ : G.Adj v.val q.snd.val := (q.adj_snd hNotNil)
  have e₂ : G.Adj v.val q.penultimate.val := (q.adj_penultimate hNotNil).symm
  have hDepth (w : closedBall G root r) (hw : w ∈ q.support) : depth w ≤ depth v :=
    hMax w (List.mem_toFinset.mpr ((p.mem_support_rotate_iff v hvList).mp hw))
  have h₁ := hDepth q.snd (List.mem_of_mem_tail (q.snd_mem_tail_support hNotNil))
  have h₂ := hDepth q.penultimate (List.mem_of_mem_dropLast (q.penultimate_mem_dropLast_support hNotNil))
  have h₁' : G.dist root q.snd.val + 1 = G.dist root v.val := by
    rcases adjacent_depths hGirth v.property q.snd.property e₁ with h | h
    · change G.dist root q.snd.val ≤ G.dist root v.val at h₁
      omega
    · exact h
  have h₂' : G.dist root q.penultimate.val + 1 = G.dist root v.val := by
    rcases adjacent_depths hGirth v.property q.penultimate.property e₂ with h | h
    · change G.dist root q.penultimate.val ≤ G.dist root v.val at h₂
      omega
    · exact h
  exact hq.snd_ne_penultimate (Subtype.ext (nearer_neighbors_eq hGirth v.property e₁ e₂ h₁' h₂'))

end CubicLeafRule
