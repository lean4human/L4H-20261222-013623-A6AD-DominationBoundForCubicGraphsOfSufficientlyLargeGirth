import InitialRootLaw

namespace CubicLeafRule.RootSupport

open ReferenceTree AddressRoot BranchLaw WeightedBranches


def support {n : ℕ} (out : RootBranches n) : Finset (Fin 3) :=
  Finset.univ.filter (fun i => (out i).isSome)

@[simp] theorem mem_support {n : ℕ} (out : RootBranches n) (i : Fin 3) :
    i ∈ support out ↔ (out i).isSome := by simp [support]

def childAt {n : ℕ} (out : RootBranches n) (i : support out) : BranchLaw.Tree n :=
  (out i.val).get ((mem_support out i.val).mp i.property)

theorem some_childAt {n : ℕ} (out : RootBranches n) (i : support out) :
    some (childAt out i) = out i.val := Option.some_get _

theorem none_of_not_mem {n : ℕ} (out : RootBranches n) {i : Fin 3} (hi : i ∉ support out) :
    out i = none := by
  have h := (mem_support out i).not.mp hi
  cases hOut : out i <;> simp_all

/-- Place a family of possibly absent children back in their original root slots. -/
def scatter {n : ℕ} (K : Finset (Fin 3)) (f : K → Option (BranchLaw.Tree n)) (i : Fin 3) :
    Option (BranchLaw.Tree n) := if h : i ∈ K then f ⟨i, h⟩ else none

theorem scatter_mem {n : ℕ} (K : Finset (Fin 3)) (f : K → Option (BranchLaw.Tree n))
    (i : Fin 3) (h : i ∈ K) : scatter K f i = f ⟨i, h⟩ := by simp [scatter, h]

theorem scatter_not_mem {n : ℕ} (K : Finset (Fin 3)) (f : K → Option (BranchLaw.Tree n))
    (i : Fin 3) (h : i ∉ K) : scatter K f i = none := by simp [scatter, h]

def pack {n : ℕ} (K : Finset (Fin 3)) (f : K → BranchLaw.Tree n) : RootBranches n :=
  scatter K (fun i => some (f i))

@[simp] theorem support_pack {n : ℕ} (K : Finset (Fin 3)) (f : K → BranchLaw.Tree n) :
    support (pack K f) = K := by
  ext i
  rw [mem_support]
  by_cases h : i ∈ K <;> simp [pack, scatter, h]

theorem scatter_restrict {n : ℕ} (K : Finset (Fin 3)) (out : RootBranches n)
    (h : support out ⊆ K) : scatter K (fun i => out i.val) = out := by
  funext i
  by_cases hi : i ∈ K
  · exact scatter_mem K _ i hi
  · rw [scatter_not_mem K _ i hi, none_of_not_mem out (fun hs => hi (h hs))]

theorem scatter_injective {n : ℕ} (K : Finset (Fin 3)) :
    Function.Injective (scatter (n := n) K) := by
  intro f g h
  funext i
  have he := congrFun h i.val
  simpa only [scatter_mem K _ i.val i.property] using he

private theorem pack_childAt {n : ℕ} (out : RootBranches n) : pack (support out) (childAt out) = out := by
  have := scatter_restrict (support out) out (fun _ h => h)
  have hChildren : (fun i : support out => some (childAt out i)) = fun i => out i.val :=
    funext (some_childAt out)
  unfold pack
  rwa [hChildren]

/-- Equivalent coordinates for the occupied root slots and their present branch shapes. -/
noncomputable def indexedForest (n : ℕ) : (Σ K : Finset (Fin 3), K → BranchLaw.Tree n) ≃ RootBranches n :=
  Equiv.ofBijective (fun s => pack s.1 s.2) (by
    constructor
    · rintro ⟨K, f⟩ ⟨L, g⟩ h
      have hKL : K = L := by simpa using congrArg support h
      subst L
      have hg := scatter_injective K h
      exact congrArg (Sigma.mk K) (funext (fun i => Option.some.inj (congrFun hg i)))
    · intro out
      exact ⟨⟨support out, childAt out⟩, pack_childAt out⟩)

theorem twoPresent_iff {n : ℕ} (out : RootBranches n) :
    twoPresent out ↔ 2 ≤ (support out).card := by
  change _ ↔ 1 < (support out).card
  rw [Finset.one_lt_card_iff]
  simp only [twoPresent, mem_support]
  constructor
  · rintro ⟨b, c, hNe, hb, hc⟩
    exact ⟨b, c, hb, hc, hNe⟩
  · rintro ⟨b, c, hb, hc, hNe⟩
    exact ⟨b, c, hNe, hb, hc⟩

/-- Factor a product over all slots into the occupied factors and the common absent factor. -/
theorem slot_product {n : ℕ} (out : RootBranches n) (m : Option (BranchLaw.Tree n) → ℚ) :
    (∏ i, m (out i)) =
      (∏ i : support out, m (some (childAt out i))) * m none ^ (3 - (support out).card) := by
  rw [← Finset.prod_mul_prod_compl (support out) (fun i => m (out i))]
  have hOn : (∏ i : support out, m (some (childAt out i))) = ∏ i ∈ support out, m (out i) := by
    simp only [some_childAt]
    exact Finset.prod_coe_sort (s := support out) (f := fun i => m (out i))
  rw [hOn]
  have hOff : (∏ i ∈ (support out)ᶜ, m (out i)) = ∏ _ ∈ (support out)ᶜ, m none := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [none_of_not_mem out (Finset.mem_compl.mp hi)]
  rw [hOff, Finset.prod_const, Finset.card_compl, Fintype.card_fin]

def shapeMass (s : Weights) (n : ℕ) (out : RootBranches n) : ℚ :=
  ∏ i : support out, treeWeight s n (childAt out i)

theorem shapeMass_pack (s : Weights) (n : ℕ) (K : Finset (Fin 3)) (f : K → BranchLaw.Tree n) :
    shapeMass s n (pack K f) = ∏ i, treeWeight s n (f i) := by
  let h := support_pack K f
  let e : support (pack K f) ≃ K := Equiv.subtypeEquivRight (fun i => by rw [h])
  unfold shapeMass
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (treeWeight s n)
  apply Option.some.inj
  rw [some_childAt]
  change scatter K (fun j => some (f j)) i.val = some (f (e i))
  exact scatter_mem K _ i.val (e i).property

theorem shapeMass_normalized (s : Weights) (n : ℕ) (K : Finset (Fin 3)) :
    (∑ f : K → BranchLaw.Tree n, shapeMass s n (pack K f)) = 1 := by
  classical
  simp_rw [shapeMass_pack]
  rw [← Fintype.prod_sum]
  simp [treeWeight_normalized]

def seedSupportWeight (r : ℚ) (K : Finset (Fin 3)) : ℚ :=
  r ^ 4 * (r * r) ^ K.card * (1 - r * r) ^ (3 - K.card)

theorem uniform_seed_factor (n : ℕ) (out : RootBranches n) :
    imageWeight (fun f : Address (n + 2) → Fin 16 => AddressSeed.initialForest (SeedLaw.seedStatus ∘ f)
        n (by omega)) (fun _ => (1 : ℚ) / Nat.card (Address (n + 2) → Fin 16)) (some out) =
      seedSupportWeight (15 / 16) (support out) * shapeMass (exactWeights 0) n out := by
  rw [InitialRootLaw.initialForest_mass_uniform, slot_product]
  simp only [InitialRootLaw.initialSlotWeight, SeedLaw.initialWeights_match, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, seedSupportWeight, shapeMass, mul_pow]
  ac_rfl

end CubicLeafRule.RootSupport
