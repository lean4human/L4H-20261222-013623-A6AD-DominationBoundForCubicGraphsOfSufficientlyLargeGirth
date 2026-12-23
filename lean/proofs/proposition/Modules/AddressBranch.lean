import AddressGraph
import BranchLaw

namespace CubicLeafRule.AddressBranch

open ReferenceTree AddressGraph WeightedBranches BranchLaw


variable {depth : ℕ} {α β : Type}

open Classical in
private noncomputable def whenPresent (R : Set (Address depth)) (v : Address depth)
    (x : α) : Option α := if v ∈ R then some x else none

open Classical in
/-- The ordered shape below a branch top, through `n` more levels. Edges to absent vertices
are omitted. At a leaf of the reference tree the shape has no children. -/
noncomputable def shape (R : Set (Address depth)) (b : Fin 3) : (n : ℕ) → Path depth → BranchLaw.Tree n
  | 0, _ => ()
  | n + 1, p => if h : p.val.length + 1 < depth then
      let l := extendPath p false h
      let r := extendPath p true h
      keepPair (whenPresent R (node b l) (shape R b n l))
        (whenPresent R (node b r) (shape R b n r))
    else none

noncomputable def branch (R : Set (Address depth)) (b : Fin 3) (n : ℕ) (p : Path depth) :
    Option (BranchLaw.Tree n) := whenPresent R (node b p) (shape R b n p)

theorem branch_of_mem {R : Set (Address depth)} {b : Fin 3} {p : Path depth}
    (h : node b p ∈ R) (n : ℕ) : branch R b n p = some (shape R b n p) := by
  simp [branch, whenPresent, h]

theorem branch_of_notMem {R : Set (Address depth)} {b : Fin 3} {p : Path depth}
    (h : node b p ∉ R) (n : ℕ) : branch R b n p = none := by
  simp [branch, whenPresent, h]

theorem shape_succ (R : Set (Address depth)) (b : Fin 3) (n : ℕ) (p : Path depth)
    (h : p.val.length + 1 < depth) : shape R b (n + 1) p =
      keepPair (branch R b n (extendPath p false h)) (branch R b n (extendPath p true h)) := by
  rw [shape]
  change (if hp : p.val.length + 1 < depth then
    keepPair (branch R b n (extendPath p false hp)) (branch R b n (extendPath p true hp))
    else (none : Offspring (BranchLaw.Tree n))) = _
  exact dite_eq_left h

private theorem everyChild_shape {P : α → Prop} {Q : Address depth → Prop}
    (R : Set (Address depth)) (b : Fin 3) (p : Path depth) (h : p.val.length + 1 < depth)
    (l r : α) (hl : Q (node b (extendPath p false h)) ↔ P l)
    (hr : Q (node b (extendPath p true h)) ↔ P r) :
    ((∃ v, LeafRound.Child (AddressGraph.graph depth) R (parentAddress (node b p)) (node b p) v) ∧
      ∀ v, LeafRound.Child (AddressGraph.graph depth) R (parentAddress (node b p)) (node b p) v → Q v) ↔
      everyChild P (keepPair (whenPresent R (node b (extendPath p false h)) l)
        (whenPresent R (node b (extendPath p true h)) r)) := by
  classical
  simp_rw [children_iff R b p h]
  by_cases hLeft : node b (extendPath p false h) ∈ R <;>
    by_cases hRight : node b (extendPath p true h) ∈ R <;>
    simp [whenPresent, hLeft, hRight, keepPair, everyChild, single, pair, or_imp, forall_and, hl, hr]
  all_goals
    intros
    first | exact ⟨_, Or.inl ⟨rfl, hLeft⟩⟩ | exact ⟨_, Or.inr ⟨rfl, hRight⟩⟩

theorem branchA_shape (R : Set (Address depth)) (b : Fin 3) (n : ℕ) (p : Path depth)
    (h : p.val.length + 1 < depth) :
    LeafRound.BranchA (AddressGraph.graph depth) R (parentAddress (node b p)) (node b p) ↔
      eventA (shape R b (n + 1) p) := by
  rw [shape_succ R b n p h]
  simpa [LeafRound.BranchA, eventA, branch] using everyChild_shape (Q := fun _ => True) (P := fun _ => True)
    R b p h (shape R b n (extendPath p false h)) (shape R b n (extendPath p true h)) Iff.rfl Iff.rfl

theorem branchB_shape (R : Set (Address depth)) (b : Fin 3) (n : ℕ) (p : Path depth)
    (h : p.val.length + 2 < depth) :
    LeafRound.BranchB (AddressGraph.graph depth) R (parentAddress (node b p)) (node b p) ↔
      eventB (shape R b (n + 2) p) := by
  have hp : p.val.length + 1 < depth := by omega
  rw [shape_succ R b (n + 1) p hp]
  have childA (j : Bool) :
      LeafRound.BranchA (AddressGraph.graph depth) R (node b p) (node b (extendPath p j hp)) ↔
        eventA (shape R b (n + 1) (extendPath p j hp)) := by
    rw [← parent_extendPath b p j hp]
    exact branchA_shape R b n _ (by simp [extendPath]; omega)
  exact everyChild_shape R b p hp _ _ (childA false) (childA true)

theorem branchC_shape (R : Set (Address depth)) (b : Fin 3) (n : ℕ) (p : Path depth)
    (h : p.val.length + 3 < depth) :
    LeafRound.BranchC (AddressGraph.graph depth) R (parentAddress (node b p)) (node b p) ↔
      eventC (shape R b (n + 3) p) := by
  have hp : p.val.length + 1 < depth := by omega
  rw [shape_succ R b (n + 2) p hp]
  have childB (j : Bool) :
      LeafRound.BranchB (AddressGraph.graph depth) R (node b p) (node b (extendPath p j hp)) ↔
        eventB (shape R b (n + 2) (extendPath p j hp)) := by
    rw [← parent_extendPath b p j hp]
    exact branchB_shape R b n _ (by simp [extendPath]; omega)
  exact everyChild_shape R b p hp _ _ (childB false) (childB true)

private theorem retain_keepPair (f : α → Option β) (l r : Option α) :
    retain f (keepPair l r) = keepPair (l.bind f) (r.bind f) := by
  cases l with
  | none =>
    cases r with
    | none => rfl
    | some r =>
      change (f r).map Sum.inl = keepPair none (f r)
      cases f r <;> rfl
  | some l =>
    cases r with
    | none =>
      change (f l).map Sum.inl = keepPair (f l) none
      cases f l <;> rfl
    | some r => rfl

/-- If the top survives this round, its actual residual shape is the pruned old shape. The
input includes three extra levels, enough to inspect every retained child's event `C`. -/
theorem shape_survivors (R : Set (Address depth)) (b : Fin 3) (n : ℕ) (p : Path depth)
    (h : p.val.length + (n + 3) < depth)
    (hTop : node b p ∈ LeafRound.survivors (AddressGraph.graph depth) R) :
    shape (LeafRound.survivors (AddressGraph.graph depth) R) b n p =
      prune n (shape R b (n + 3) p) := by
  classical
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hp : p.val.length + 1 < depth := by omega
    let S := LeafRound.survivors (AddressGraph.graph depth) R
    have hChild (j : Bool) : branch S b n (extendPath p j hp) =
        (branch R b (n + 3) (extendPath p j hp)).bind (updateChild n) := by
      let q := extendPath p j hp
      change branch S b n q = (branch R b (n + 3) q).bind (updateChild n)
      by_cases hOld : node b q ∈ R
      · have hAdj : LeafRound.Active (AddressGraph.graph depth) R (node b p) (node b q) :=
          ⟨(adj_iff _ _).mpr (Or.inl ⟨by simp [node], parent_extendPath b p j hp⟩), hOld⟩
        have hFit : q.val.length + (n + 3) < depth := by simp [q, extendPath]; omega
        have hEvent : node b q ∈ S ↔ eventC (shape R b (n + 3) q) := by
          rw [LeafRound.child_survives_iff hTop hAdj, ← parent_extendPath b p j hp]
          exact branchC_shape R b n q (by omega)
        rw [branch_of_mem hOld]
        by_cases hLive : node b q ∈ S
        · rw [branch_of_mem hLive, ih q hFit hLive]
          change some (prune n (shape R b (n + 3) q)) = updateChild n (shape R b (n + 3) q)
          simp [updateChild, hEvent.mp hLive]
        · rw [branch_of_notMem hLive]
          change none = updateChild n (shape R b (n + 3) q)
          simp [updateChild, hEvent.not.mp hLive]
      · have hAbsent : node b q ∉ S := fun hv => hOld hv.1
        rw [branch_of_notMem hAbsent, branch_of_notMem hOld]
        rfl
    change shape S b (n + 1) p = prune (n + 1) (shape R b (n + 3 + 1) p)
    rw [shape_succ S b n p hp, shape_succ R b (n + 3) p hp]
    change _ = retain (updateChild n) (keepPair _ _)
    rw [retain_keepPair, hChild false, hChild true]

end CubicLeafRule.AddressBranch
