import AddressRoot
import SeedLaw

namespace CubicLeafRule.AddressSeed

open ReferenceTree AddressGraph AddressBranch SeedLaw

variable {depth : ℕ}

def seeds (f : Address depth → Bool) : Set (Address depth) := {v | f v = true}

theorem uniform_seeds (f : Address depth → Fin 16) :
    seeds (seedStatus ∘ f) = f ⁻¹' ({0} : Set (Fin 16)) := by
  ext v
  simp [seeds, seedStatus]

def initialRemaining (f : Address depth → Bool) : Set (Address depth) :=
  remaining (AddressGraph.graph depth) (seeds f) 0

theorem remaining_iff_labels (f : Address depth → Bool) (v : Address depth) :
    v ∈ initialRemaining f ↔ f v = false ∧
      ∀ w, (AddressGraph.graph depth).Adj v w → f w = false := by
  change (¬ (f v = true ∨ ∃ w, f w = true ∧ (AddressGraph.graph depth).Adj v w)) ↔ _
  constructor
  · intro h
    refine ⟨?_, fun w hw => ?_⟩
    · cases hv : f v
      · rfl
      · exact (h (Or.inl hv)).elim
    · cases hl : f w
      · rfl
      · exact (h (Or.inr ⟨w, hl, hw⟩)).elim
  · rintro ⟨hv, hNeighbors⟩ (h | ⟨w, hw, hAdj⟩)
    · simp [hv] at h
    · simp [hNeighbors w hAdj] at hw

theorem root_remaining_iff (f : Address depth → Bool) (hd : 0 < depth) :
    none ∈ initialRemaining f ↔ f none = false ∧
      ∀ b, f (node b (emptyPath hd)) = false := by
  rw [remaining_iff_labels]
  constructor
  · rintro ⟨hRoot, hAdj⟩
    exact ⟨hRoot, fun b => hAdj _ ((root_neighbors hd _).mpr ⟨b, rfl⟩)⟩
  · rintro ⟨hRoot, hChildren⟩
    refine ⟨hRoot, fun v hAdj => ?_⟩
    obtain ⟨b, rfl⟩ := (root_neighbors hd v).mp hAdj
    exact hChildren b

theorem nonroot_remaining_iff (f : Address depth → Bool) (b : Fin 3) (p : Path depth)
    (hp : p.val.length + 1 < depth) : node b p ∈ initialRemaining f ↔
      f (node b p) = false ∧ f (parentAddress (node b p)) = false ∧
        f (node b (extendPath p false hp)) = false ∧ f (node b (extendPath p true hp)) = false := by
  rw [remaining_iff_labels]
  constructor
  · rintro ⟨hTop, hNeighbors⟩
    have hChild (j : Bool) : (AddressGraph.graph depth).Adj (node b p) (node b (extendPath p j hp)) :=
      (adj_iff _ _).mpr (Or.inl ⟨by simp [node], parent_extendPath b p j hp⟩)
    exact ⟨hTop, hNeighbors _ (adj_parent b p), hNeighbors _ (hChild false), hNeighbors _ (hChild true)⟩
  · rintro ⟨hTop, hParent, hLeft, hRight⟩
    refine ⟨hTop, fun v hv => ?_⟩
    classical
    by_cases h : v = parentAddress (node b p)
    · exact h ▸ hParent
    · rcases (adj_other_than_parent b p hp v).mp ⟨hv, h⟩ with rfl | rfl
      · exact hLeft
      · exact hRight

/-- Read exactly `n` descendant levels under one address, with the first edge `false` ordered
before `true`. The fit proof ensures every label read belongs to the finite reference tree. -/
def labelsBelow (f : Address depth → Bool) (b : Fin 3) :
    (n : ℕ) → (p : Path depth) → p.val.length + n < depth → DescendantLabels n
  | 0, _, _ => ()
  | n + 1, p, h =>
    let hp : p.val.length + 1 < depth := by omega
    let l := extendPath p false hp
    let r := extendPath p true hp
    ((f (node b l), f (node b r)), labelsBelow f b n l (by simp [l, extendPath]; omega),
      labelsBelow f b n r (by simp [r, extendPath]; omega))

/-- The actual component after seeding has the branch shape from `SeedLaw` when the branch
top and its parent both have false seed flags. -/
theorem initial_branch_eq (f : Address depth → Bool) (b : Fin 3) (n : ℕ) (p : Path depth)
    (h : p.val.length + (n + 1) < depth) (hTop : f (node b p) = false)
    (hParent : f (parentAddress (node b p)) = false) :
    branch (initialRemaining f) b n p = initialBranch n (labelsBelow f b (n + 1) p h) := by
  induction n generalizing p with
  | zero =>
    have hp : p.val.length + 1 < depth := h
    have hEq := nonroot_remaining_iff f b p hp
    simp only [hTop, hParent, true_and] at hEq
    by_cases hc : f (node b (extendPath p false hp)) = false ∧ f (node b (extendPath p true hp)) = false
    · rw [branch_of_mem (hEq.mpr hc)]
      simp [shape, initialBranch, labelsBelow, hc]
    · rw [branch_of_notMem (hEq.not.mpr hc)]
      simp [initialBranch, labelsBelow, hc]
  | succ n ih =>
    have hp : p.val.length + 1 < depth := by omega
    let l := extendPath p false hp
    let r := extendPath p true hp
    have hEq : node b p ∈ initialRemaining f ↔ f (node b l) = false ∧ f (node b r) = false := by
      simpa only [hTop, hParent, true_and] using nonroot_remaining_iff f b p hp
    by_cases hc : f (node b l) = false ∧ f (node b r) = false
    · have hl : l.val.length + (n + 1) < depth := by simp [l, extendPath]; omega
      have hr : r.val.length + (n + 1) < depth := by simp [r, extendPath]; omega
      have hLeft := ih l hl hc.1 (by simpa [l, parent_extendPath] using hTop)
      have hRight := ih r hr hc.2 (by simpa [r, parent_extendPath] using hTop)
      rw [branch_of_mem (hEq.mpr hc), shape_succ (initialRemaining f) b n p hp]
      change some (WeightedBranches.keepPair (branch (initialRemaining f) b n l)
        (branch (initialRemaining f) b n r)) = _
      rw [hLeft, hRight]
      simp [initialBranch, labelsBelow, hc, l, r]
      rfl
    · rw [branch_of_notMem (hEq.not.mpr hc)]
      simp [initialBranch, labelsBelow, hc, l, r]

open Classical in
/-- The initial ordered forest, from independent seed flags at the root and its descendants. -/
noncomputable def initialForest (f : Address depth → Bool) (n : ℕ) (h : n + 1 < depth) :
    Option (AddressRoot.RootBranches n) :=
  let hd : 0 < depth := by omega
  if f none = false ∧ ∀ b, f (node b (emptyPath hd)) = false then
    some (fun b => initialBranch n (labelsBelow f b (n + 1) (emptyPath hd)
      (by simpa [emptyPath] using h)))
  else none

theorem initial_forest_eq (f : Address depth → Bool) (n : ℕ) (h : n + 1 < depth) :
    AddressRoot.forest (initialRemaining f) (by omega : 0 < depth) n = initialForest f n h := by
  classical
  have hd : 0 < depth := by omega
  let S := initialRemaining f
  have hBefore := root_remaining_iff f hd
  by_cases hRoot : none ∈ S
  · have hFlags := hBefore.mp hRoot
    change AddressRoot.forest S hd n = _
    simp only [AddressRoot.forest, hRoot, ite_true, initialForest, hFlags]
    congr 1
    funext b
    exact initial_branch_eq f b n (emptyPath hd) (by simpa [emptyPath] using h) (hFlags.2 b)
      (by simpa only [parent_emptyPath] using hFlags.1)
  · change AddressRoot.forest S hd n = _
    simp [AddressRoot.forest, hRoot, initialForest, hBefore.not.mp hRoot]

/-- At every round with enough input depth, the forest obtained from seeds and the abstract
pruning iterations is the actual ordered forest of the reference graph. -/
theorem initial_forest_iterate (f : Address depth → Bool) (rounds n : ℕ)
    (h : n + 3 * rounds + 1 < depth) :
    AddressRoot.iterate rounds n (initialForest f (n + 3 * rounds) h) =
      AddressRoot.forest (remaining (AddressGraph.graph depth) (seeds f) rounds)
        (by omega : 0 < depth) n := by
  rw [← initial_forest_eq]
  simpa only [initialRemaining, Nat.zero_add] using
    AddressRoot.iterate_remaining (seeds f) (by omega) rounds n 0 (by omega)

theorem twenty_round_forest (f : Address 62 → Bool) :
    AddressRoot.iterate 20 0 (initialForest f 60 (by decide)) =
      AddressRoot.forest (remaining (AddressGraph.graph 62) (seeds f) 20) (by decide) 0 :=
  initial_forest_iterate f 20 0 (by decide)

end CubicLeafRule.AddressSeed
