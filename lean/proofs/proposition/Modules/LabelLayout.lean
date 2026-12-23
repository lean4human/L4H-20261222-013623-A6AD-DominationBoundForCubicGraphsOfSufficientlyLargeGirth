import AddressSeed

namespace CubicLeafRule.LabelLayout

open ReferenceTree AddressGraph AddressSeed SeedLaw

abbrev Labels (n : ℕ) := Bool × (Fin 3 → Bool × DescendantLabels n)

private def prepend {n : ℕ} (j : Bool) (p : Path n) : Path (n + 1) :=
  ⟨j :: p.val, by simpa using p.property⟩

private def splitPath (n : ℕ) : Path (n + 1) ≃ Option (Bool × Path n) where
  toFun x := match x with
    | ⟨[], _⟩ => none
    | ⟨j :: p, h⟩ => some (j, ⟨p, by simpa using h⟩)
  invFun x := match x with
    | none => emptyPath (Nat.zero_lt_succ n)
    | some (j, p) => prepend j p
  left_inv := by rintro ⟨_ | ⟨j, p⟩, hp⟩ <;> rfl
  right_inv := by rintro (_ | ⟨j, p⟩) <;> rfl

private instance : IsEmpty (Path 0) := ⟨fun p => Nat.not_lt_zero _ p.property⟩

noncomputable instance pathFintype : (n : ℕ) → Fintype (Path n)
  | 0 => Fintype.ofIsEmpty
  | n + 1 =>
    letI := pathFintype n
    Fintype.ofEquiv (Option (Bool × Path n)) (splitPath n).symm

private def onOption (α β : Type) : (Option α → β) ≃ β × (α → β) where
  toFun f := (f none, fun a => f (some a))
  invFun x := fun a => a.elim x.1 x.2
  left_inv := fun f => funext (fun a => by cases a <;> rfl)
  right_inv := fun x => by cases x; rfl

private def onBool (α : Type) : (Bool → α) ≃ α × α where
  toFun f := (f false, f true)
  invFun x := fun b => if b then x.2 else x.1
  left_inv := fun f => funext (fun b => by cases b <;> rfl)
  right_inv := fun x => by cases x; rfl

private def pathLayer (n : ℕ) :
    (Path (n + 1) → Bool) ≃ Bool × ((Path n → Bool) × (Path n → Bool)) :=
  ((splitPath n).arrowCongr (Equiv.refl Bool)).trans <|
    (onOption (Bool × Path n) Bool).trans <|
      Equiv.prodCongr (Equiv.refl Bool)
        ((Equiv.curry Bool (Path n) Bool).trans (onBool (Path n → Bool)))

private def emptyLabels : ((Path 0 → Bool) × (Path 0 → Bool)) ≃ Unit where
  toFun _ := ()
  invFun _ := (fun p => isEmptyElim p, fun p => isEmptyElim p)
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Read a branch's top flag and all flags below it in the same order as `labelsBelow`. -/
def pathLabels : (n : ℕ) → (Path (n + 1) → Bool) ≃ Bool × DescendantLabels n
  | 0 => (pathLayer 0).trans (Equiv.prodCongr (Equiv.refl Bool) emptyLabels)
  | n + 1 => (pathLayer (n + 1)).trans (Equiv.prodCongr (Equiv.refl Bool)
      ((Equiv.prodCongr (pathLabels n) (pathLabels n)).trans (Equiv.prodProdProdComm _ _ _ _)))

theorem pathLabels_top (n : ℕ) (f : Path (n + 1) → Bool) :
    (pathLabels n f).1 = f (emptyPath (Nat.zero_lt_succ n)) := by
  cases n <;> rfl

theorem pathLabels_succ (n : ℕ) (f : Path (n + 2) → Bool) :
    (pathLabels (n + 1) f).2 =
      let l := pathLabels n (fun p => f (prepend false p))
      let r := pathLabels n (fun p => f (prepend true p))
      ((l.1, r.1), l.2, r.2) := rfl

private def pullBack {depth : ℕ} (f : Address depth → Bool) (b : Fin 3) (p : Path depth)
    (n : ℕ) (h : p.val.length + n < depth) (q : Path (n + 1)) : Bool :=
  f (node b ⟨p.val ++ q.val, by
    have hq := q.property
    simp only [List.length_append]
    omega⟩)

private theorem pullBack_empty {depth : ℕ} (f : Address depth → Bool) (b : Fin 3) (p : Path depth)
    (n : ℕ) (h : p.val.length + n < depth) :
    pullBack f b p n h (emptyPath (Nat.zero_lt_succ n)) = f (node b p) := by
  unfold pullBack
  congr 2
  exact Subtype.ext (by simp [emptyPath])

private theorem pullBack_prepend {depth : ℕ} (f : Address depth → Bool) (b : Fin 3) (p : Path depth)
    (n : ℕ) (h : p.val.length + (n + 1) < depth) (j : Bool) (hp : p.val.length + 1 < depth)
    (hc : (extendPath p j hp).val.length + n < depth) :
    (fun q => pullBack f b p (n + 1) h (prepend j q)) = pullBack f b (extendPath p j hp) n hc := by
  funext q
  unfold pullBack
  congr 2
  exact Subtype.ext (by simp [prepend, extendPath])

theorem pathLabels_below {depth : ℕ} (f : Address depth → Bool) (b : Fin 3) (p : Path depth)
    (n : ℕ) (h : p.val.length + n < depth) :
    (pathLabels n (pullBack f b p n h)).2 = labelsBelow f b n p h := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hp : p.val.length + 1 < depth := by omega
    have hl : (extendPath p false hp).val.length + n < depth := by simp [extendPath]; omega
    have hr : (extendPath p true hp).val.length + n < depth := by simp [extendPath]; omega
    rw [pathLabels_succ, pullBack_prepend f b p n h false hp hl,
      pullBack_prepend f b p n h true hp hr]
    simp only [pathLabels_top, pullBack_empty, ih]
    rfl

/-- Equivalent coordinates for the root flag and the three labelled branches. -/
def treeLabels (n : ℕ) : (Address (n + 1) → Bool) ≃ Labels n :=
  (onOption (Fin 3 × Path (n + 1)) Bool).trans <|
    Equiv.prodCongr (Equiv.refl Bool) ((Equiv.curry (Fin 3) (Path (n + 1)) Bool).trans
      (Equiv.piCongrRight (fun _ => pathLabels n)))

theorem treeLabels_root (n : ℕ) (f : Address (n + 1) → Bool) : (treeLabels n f).1 = f none := rfl

theorem treeLabels_top (n : ℕ) (f : Address (n + 1) → Bool) (b : Fin 3) :
    ((treeLabels n f).2 b).1 = f (node b (emptyPath (by omega))) :=
  pathLabels_top n (fun p => f (node b p))

theorem treeLabels_below (n : ℕ) (f : Address (n + 1) → Bool) (b : Fin 3) :
    ((treeLabels n f).2 b).2 =
      labelsBelow f b n (emptyPath (by omega)) (by simp [emptyPath]) := by
  have h : (fun p : Path (n + 1) => f (node b p)) =
      pullBack f b (emptyPath (by omega)) n (by simp [emptyPath]) := by
    funext p
    simp [pullBack, emptyPath]
  change (pathLabels n (fun p => f (node b p))).2 = _
  rw [h]
  exact pathLabels_below f b (emptyPath (by omega)) n (by simp [emptyPath])

theorem branch_label_weight (r : ℚ) (n : ℕ) (f : Path (n + 1) → Bool) :
    (∏ p, labelWeight r (f p)) =
      labelWeight r (pathLabels n f).1 * labelsWeight r n (pathLabels n f).2 := by
  induction n with
  | zero =>
    rw [← (splitPath 0).symm.prod_comp (fun p => labelWeight r (f p)), Fintype.prod_option]
    simp [splitPath, pathLabels_top, labelsWeight]
  | succ n ih =>
    rw [← (splitPath (n + 1)).symm.prod_comp (fun p => labelWeight r (f p)), Fintype.prod_option,
      Fintype.prod_prod_type, Fintype.prod_bool, pathLabels_top, pathLabels_succ]
    change labelWeight r (f (emptyPath _)) *
        ((∏ p, labelWeight r (f (prepend true p))) * ∏ p, labelWeight r (f (prepend false p))) = _
    rw [ih (fun p => f (prepend true p)), ih (fun p => f (prepend false p))]
    simp only [labelsWeight, pairWeight]
    ring

def layoutWeight (r : ℚ) (n : ℕ) (x : Labels n) : ℚ :=
  labelWeight r x.1 * ∏ b, labelWeight r (x.2 b).1 * labelsWeight r n (x.2 b).2

theorem tree_label_weight (r : ℚ) (n : ℕ) (f : Address (n + 1) → Bool) :
    (∏ v, labelWeight r (f v)) = layoutWeight r n (treeLabels n f) := by
  rw [Fintype.prod_option, Fintype.prod_prod_type]
  unfold layoutWeight
  rw [treeLabels_root]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  exact branch_label_weight r n (fun p => f (node b p))

end CubicLeafRule.LabelLayout
