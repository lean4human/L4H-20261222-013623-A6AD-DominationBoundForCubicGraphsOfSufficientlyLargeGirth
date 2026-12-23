import CubicLeafReference

namespace CubicLeafRule.ReferenceTree

open SimpleGraph

/-- The number of vertices through level `depth` in the rooted cubic tree. -/
def size : ℕ → ℕ
  | 0 => 1
  | depth + 1 => 2 * size depth + 2

private theorem size_pos (depth : ℕ) : 0 < size depth := by
  cases depth <;> simp [size]

private theorem size_mono : Monotone size :=
  monotone_nat_of_le_succ fun d => by simp [size]; omega

private def parent (n : ℕ) : ℕ := (n - 2) / 2

private theorem parent_lt {n : ℕ} (hn : 0 < n) : parent n < n := by
  unfold parent
  omega

/-- Number the vertices by layers, with the root numbered zero. -/
def graph (depth : ℕ) : SimpleGraph (Fin (size depth)) where
  Adj u v := (0 < v.val ∧ parent v.val = u.val) ∨ (0 < u.val ∧ parent u.val = v.val)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => h.elim (fun h => (parent_lt h.1).ne h.2)
    (fun h => (parent_lt h.1).ne h.2)⟩

instance (depth : ℕ) : DecidableRel (graph depth).Adj := fun u v => by
  change Decidable ((0 < v.val ∧ parent v.val = u.val) ∨
    (0 < u.val ∧ parent u.val = v.val))
  infer_instance

def root (depth : ℕ) : Fin (size depth) := ⟨0, size_pos depth⟩

private theorem lower_neighbor {depth : ℕ} {u v : Fin (size depth)}
    (h : (graph depth).Adj u v) (hvu : v ≤ u) : v.val = parent u.val := by
  rcases h with h | h
  · exact False.elim ((parent_lt h.1).not_ge (h.2 ▸ hvu))
  · exact h.2.symm

theorem acyclic (depth : ℕ) : (graph depth).IsAcyclic := by
  classical
  intro v c hc
  let vertices := c.support.toFinset
  have hNonempty : vertices.Nonempty := ⟨v, by simp [vertices]⟩
  let u := vertices.max' hNonempty
  have hu : u ∈ c.support := by
    simpa [vertices, u] using vertices.max'_mem hNonempty
  let p := c.rotate u hu
  have hp : p.IsCycle := hc.rotate hu
  have hLe (w : Fin (size depth)) (hw : w ∈ p.support) : w ≤ u :=
    vertices.le_max' w (List.mem_toFinset.mpr ((c.mem_support_rotate_iff u hu).mp hw))
  have hFirst := lower_neighbor (p.adj_snd hp.not_nil) (hLe _ (p.getVert_mem_support 1))
  have hLast := lower_neighbor (p.adj_penultimate hp.not_nil).symm
    (hLe _ (p.getVert_mem_support (p.length - 1)))
  exact hp.snd_ne_penultimate (Fin.ext (hFirst.trans hLast.symm))

private theorem end_index_lt {depth : ℕ} {u v : Fin (size depth)}
    (p : (graph depth).Walk u v) (level : ℕ) (hu : u.val < size level) :
    v.val < size (level + p.length) := by
  induction p generalizing level with
  | nil => simpa using hu
  | @cons u w v h p ih =>
    have hw : w.val < size (level + 1) := by
      simp only [size]
      rcases h with h | h
      · unfold parent at h
        omega
      · have := parent_lt h.1
        omega
    have hLevel : level + (Walk.cons h p).length = level + 1 + p.length := by
      simp only [Walk.length_cons]
      omega
    rw [hLevel]
    exact ih (level + 1) hw

private theorem interior_index {depth : ℕ} {u : Fin (size depth)}
    (h : (graph depth).edist (root depth) u < depth) : u.val < size (depth - 1) := by
  have hReach := reachable_of_edist_ne_top (h.trans_le le_top).ne
  obtain ⟨p, hLength⟩ := hReach.exists_walk_length_eq_dist
  rw [← hReach.coe_dist_eq_edist, ← hLength, Nat.cast_lt] at h
  have hu := end_index_lt p 0 (by decide : 0 < size 0)
  simp only [Nat.zero_add] at hu
  exact hu.trans_le (size_mono (by omega))

private theorem degree_zero_index {depth : ℕ} (hdepth : 0 < depth) :
    (graph depth).degree (root depth) = 3 := by
  have hSize : 4 ≤ size depth := size_mono (show 1 ≤ depth by omega)
  let one : Fin (size depth) := ⟨1, by omega⟩
  let two : Fin (size depth) := ⟨2, by omega⟩
  let three : Fin (size depth) := ⟨3, by omega⟩
  have hNeighbors : (graph depth).neighborFinset (root depth) = {one, two, three} := by
    apply Finset.ext
    intro v
    rw [mem_neighborFinset]
    simp [graph, root, parent, one, two, three, Fin.ext_iff]
    omega
  unfold degree
  rw [hNeighbors]
  simp [one, two, three, Fin.ext_iff]

private theorem degree_positive_index {depth : ℕ} {u : Fin (size depth)} (hu : 0 < u.val)
    (hdepth : 0 < depth) (hIndex : u.val < size (depth - 1)) :
    (graph depth).degree u = 3 := by
  have hSize : size depth = 2 * size (depth - 1) + 2 := by
    cases depth with
    | zero => omega
    | succ depth => simp [size]
  let lower : Fin (size depth) := ⟨parent u.val, (parent_lt hu).trans u.isLt⟩
  let left : Fin (size depth) := ⟨2 * u.val + 2, by omega⟩
  let right : Fin (size depth) := ⟨2 * u.val + 3, by omega⟩
  have hNeighbors : (graph depth).neighborFinset u = {lower, left, right} := by
    apply Finset.ext
    intro v
    rw [mem_neighborFinset]
    simp only [graph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      lower, left, right]
    unfold parent
    omega
  have hParent := parent_lt hu
  unfold degree
  rw [hNeighbors]
  have h₁ : lower ≠ left := by intro h; have := Fin.ext_iff.mp h; simp [lower, left] at this; omega
  have h₂ : lower ≠ right := by
    intro h
    have := Fin.ext_iff.mp h
    simp [lower, right] at this
    omega
  have h₃ : left ≠ right := by simp [left, right, Fin.ext_iff]
  simp [h₁, h₂, h₃]

theorem cubicInterior (depth : ℕ) : CubicInterior (graph depth) (root depth) depth := by
  intro u h
  have hDepth : 0 < depth := by
    simpa using (zero_le.trans_lt h : (0 : ℕ∞) < depth)
  by_cases hu : u.val = 0
  · have hRoot : u = root depth := Fin.ext hu
    rw [hRoot]
    exact degree_zero_index hDepth
  · exact degree_positive_index (Nat.pos_of_ne_zero hu) hDepth (interior_index h)

theorem target_of_tree_rate
    (hRate : outputRate (graph 61) (root 61) 20 ({0} : Set (Fin 16)) ≤ (2999 : ℚ) / 10000) :
    cubicDominationStatement :=
  target_of_reference_rate (graph 61) (root 61) (cubicInterior 61)
    (by simp [(acyclic 61).egirth_eq_top]) hRate

end CubicLeafRule.ReferenceTree
