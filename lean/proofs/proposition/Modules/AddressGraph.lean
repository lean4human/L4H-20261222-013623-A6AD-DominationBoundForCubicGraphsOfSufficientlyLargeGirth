import CubicTreeAddress
import LeafRound

namespace CubicLeafRule.AddressGraph

open ReferenceTree

abbrev Path (depth : ℕ) := {p : List Bool // p.length < depth}

def node {depth : ℕ} (b : Fin 3) (p : Path depth) : Address depth := some (b, p)

def emptyPath {depth : ℕ} (h : 0 < depth) : Path depth := ⟨[], h⟩

def extendPath {depth : ℕ} (p : Path depth) (j : Bool) (h : p.val.length + 1 < depth) :
    Path depth := ⟨p.val ++ [j], by simpa using h⟩

def graph (depth : ℕ) : SimpleGraph (Address depth) :=
  (ReferenceTree.graph depth).comap (vertexOf depth)

noncomputable def graphIso (depth : ℕ) : graph depth ≃g ReferenceTree.graph depth where
  toEquiv := addressEquiv depth
  map_rel_iff' := Iff.rfl

theorem adj_iff {depth : ℕ} (u v : Address depth) :
    (graph depth).Adj u v ↔
      (v ≠ none ∧ parentAddress v = u) ∨ (u ≠ none ∧ parentAddress u = v) :=
  adj_iff_parentAddress u v

theorem parent_emptyPath {depth : ℕ} (b : Fin 3) (h : 0 < depth) :
    parentAddress (node b (emptyPath h)) = none := rfl

theorem parent_extendPath {depth : ℕ} (b : Fin 3) (p : Path depth) (j : Bool)
    (h : p.val.length + 1 < depth) : parentAddress (node b (extendPath p j h)) = node b p := by
  simp [node, parentAddress, extendPath]

private def level {depth : ℕ} : Address depth → ℕ
  | none => 0
  | some (_, p) => p.val.length + 1

private theorem parent_level {depth : ℕ} (a : Address depth) (ha : a ≠ none) :
    level (parentAddress a) + 1 = level a := by
  rcases a with _ | ⟨b, p⟩
  · contradiction
  · by_cases h : p.val = []
    · simp [parentAddress, level, h]
    · have hLen := List.length_pos_iff.mpr h
      simp [parentAddress, h, level, List.length_dropLast]
      omega

theorem adj_parent {depth : ℕ} (b : Fin 3) (p : Path depth) :
    (graph depth).Adj (node b p) (parentAddress (node b p)) := by
  exact (adj_iff _ _).mpr (Or.inr ⟨by simp [node], rfl⟩)

theorem root_neighbors {depth : ℕ} (h : 0 < depth) (v : Address depth) :
    (graph depth).Adj none v ↔ ∃ b, v = node b (emptyPath h) := by
  rw [adj_iff]
  rcases v with _ | ⟨c, p⟩
  · simp [node]
  · by_cases hp : p.val = []
    · constructor
      · intro _
        exact ⟨c, congrArg (node c) (Subtype.ext hp)⟩
      · intro _
        exact Or.inl ⟨by simp, by simp [parentAddress, hp]⟩
    · constructor
      · rintro (⟨_, hParent⟩ | ⟨hNone, _⟩)
        · simp [parentAddress, hp] at hParent
        · exact (hNone rfl).elim
      · rintro ⟨b, hEq⟩
        exact (hp (congrArg (fun a : Fin 3 × Path depth => a.2.val) (Option.some.inj hEq))).elim

private theorem two_child_addresses {depth : ℕ} (b : Fin 3) (p : Path depth)
    (h : p.val.length + 1 < depth) (v : Address depth) :
    (v ≠ none ∧ parentAddress v = node b p) ↔
      v = node b (extendPath p false h) ∨ v = node b (extendPath p true h) := by
  constructor
  · rintro ⟨hv, hParent⟩
    rcases v with _ | ⟨c, q⟩
    · contradiction
    · have hq : q.val ≠ [] := by
        intro hEmpty
        simp [parentAddress, hEmpty, node] at hParent
      let qParent : Path depth := ⟨q.val.dropLast, by simp only [List.length_dropLast]; omega⟩
      have hPair : (c, qParent) = (b, p) := by
        simpa [parentAddress, hq, qParent, node] using hParent
      have hArm : c = b := congrArg Prod.fst hPair
      have hVal : q.val.dropLast = p.val := congrArg (fun a : Fin 3 × Path depth => a.2.val) hPair
      subst c
      have hFull := List.dropLast_append_getLast hq
      rw [hVal] at hFull
      generalize hBit : q.val.getLast hq = j at hFull
      cases j with
      | false => exact Or.inl (congrArg (node b) (Subtype.ext hFull.symm))
      | true => exact Or.inr (congrArg (node b) (Subtype.ext hFull.symm))
  · rintro (rfl | rfl)
    · exact ⟨by simp [node], parent_extendPath b p false h⟩
    · exact ⟨by simp [node], parent_extendPath b p true h⟩

theorem adj_other_than_parent {depth : ℕ} (b : Fin 3) (p : Path depth)
    (h : p.val.length + 1 < depth) (v : Address depth) :
    ((graph depth).Adj (node b p) v ∧ v ≠ parentAddress (node b p)) ↔
      v = node b (extendPath p false h) ∨ v = node b (extendPath p true h) := by
  constructor
  · rintro ⟨hv, hNe⟩
    rcases (adj_iff _ _).mp hv with hChild | ⟨_, hp⟩
    · exact (two_child_addresses b p h v).mp hChild
    · exact (hNe hp.symm).elim
  · intro hv
    have hChild := (two_child_addresses b p h v).mpr hv
    refine ⟨(adj_iff _ _).mpr (Or.inl hChild), ?_⟩
    intro hParent
    have hUp := parent_level v hChild.1
    have hDown := parent_level (node b p) (by simp [node])
    rw [hChild.2] at hUp
    rw [← hParent] at hDown
    omega

theorem children_iff {depth : ℕ} (R : Set (Address depth)) (b : Fin 3) (p : Path depth)
    (h : p.val.length + 1 < depth) (v : Address depth) :
    LeafRound.Child (graph depth) R (parentAddress (node b p)) (node b p) v ↔
      (v = node b (extendPath p false h) ∧ v ∈ R) ∨
      (v = node b (extendPath p true h) ∧ v ∈ R) := by
  change (((graph depth).Adj (node b p) v ∧ v ∈ R) ∧
    v ≠ parentAddress (node b p)) ↔ _
  rw [and_right_comm, adj_other_than_parent b p h, or_and_right]

/-- The target can use a reference tree deeper than the dependency radius. Only its
radius-61 neighborhood enters the transfer to the cubic graph. -/
theorem target_of_address_rate {depth : ℕ} (hDepth : 61 ≤ depth)
    (hRate : outputRate (graph depth) none 20 ({0} : Set (Fin 16)) ≤ (2999 : ℚ) / 10000) :
    cubicDominationStatement := by
  classical
  let : Fintype (Address depth) := Fintype.ofEquiv (Fin (size depth)) (addressEquiv depth).symm
  have hInterior : CubicInterior (ReferenceTree.graph depth) (root depth) 61 := by
    intro v hv
    exact cubicInterior depth v (hv.trans_le (by exact_mod_cast hDepth))
  have hReference := outputRate_iso (graphIso depth) (none : Address depth) 20 ({0} : Set (Fin 16))
  have hRoot : graphIso depth none = root depth := rfl
  exact target_of_reference_rate (ReferenceTree.graph depth) (root depth) hInterior
    (by simp [(acyclic depth).egirth_eq_top]) (by rw [hRoot] at hReference; rwa [← hReference])

end CubicLeafRule.AddressGraph
