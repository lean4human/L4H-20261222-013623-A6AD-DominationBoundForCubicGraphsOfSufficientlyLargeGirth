import LeafCost
import Mathlib.Tactic

namespace LeafCost

def Encloses (b : Box) (x : ℚ) : Prop :=
  (b.lo : ℚ) / scale ≤ x ∧ x ≤ (b.hi : ℚ) / scale

private theorem scale_pos : (0 : ℚ) < scale := by norm_num [scale]

private theorem Encloses.nonneg {b : Box} {x : ℚ} (hx : Encloses b x) : 0 ≤ x :=
  (div_nonneg (Nat.cast_nonneg b.lo) scale_pos.le).trans hx.1

private theorem enclosure_one : Encloses one 1 := by
  simp [Encloses, one, div_self scale_pos.ne']

private theorem enclosure_add {a b : Box} {x y : ℚ} (hx : Encloses a x) (hy : Encloses b y) :
    Encloses (a + b) (x + y) := by
  change ((a.lo + b.lo : ℕ) : ℚ) / scale ≤ x + y ∧ x + y ≤ ((a.hi + b.hi : ℕ) : ℚ) / scale
  simpa only [Nat.cast_add, add_div] using ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

private theorem cast_sub_as_max (a b : ℕ) : ((a - b : ℕ) : ℚ) = max 0 ((a : ℚ) - b) := by
  by_cases h : a ≤ b
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left]
    exact sub_nonpos.mpr (Nat.cast_le.mpr h)
  · have h' := le_of_not_ge h
    rw [Nat.cast_sub h', max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h'))]

private theorem max_div_zero (z : ℚ) : max 0 z / scale = max 0 (z / scale) := by
  by_cases h : z ≤ 0
  · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h scale_pos.le), zero_div]
  · have h' := le_of_not_ge h
    rw [max_eq_right h', max_eq_right (div_nonneg h' scale_pos.le)]

private theorem enclosure_sub {a b : Box} {x y : ℚ} (hx : Encloses a x) (hy : Encloses b y) :
    Encloses (a - b) (max 0 (x - y)) := by
  change ((a.lo - b.hi : ℕ) : ℚ) / scale ≤ max 0 (x - y) ∧
    max 0 (x - y) ≤ ((a.hi - b.lo : ℕ) : ℚ) / scale
  simp only [cast_sub_as_max, max_div_zero, sub_div]
  exact ⟨max_le_max le_rfl (sub_le_sub hx.1 hy.2), max_le_max le_rfl (sub_le_sub hx.2 hy.1)⟩

private theorem floor_bound (m : ℕ) : ((m / scale : ℕ) : ℚ) ≤ (m : ℚ) / scale := by
  apply (le_div_iff₀ scale_pos).mpr
  exact_mod_cast Nat.div_mul_le_self m scale

private theorem ceil_bound (m : ℕ) : (m : ℚ) / scale ≤ (((m + scale - 1) / scale : ℕ) : ℚ) := by
  apply (div_le_iff₀ scale_pos).mpr
  have hn : 0 < scale := by norm_num [scale]
  have hRem := Nat.mod_lt (m + scale - 1) hn
  have hDiv := Nat.mod_add_div (m + scale - 1) scale
  have h : m ≤ scale * ((m + scale - 1) / scale) := by omega
  rw [mul_comm]
  exact_mod_cast h

private theorem enclosure_mul {a b : Box} {x y : ℚ} (hx : Encloses a x) (hy : Encloses b y) :
    Encloses (a * b) (x * y) := by
  change ((a.lo * b.lo / scale : ℕ) : ℚ) / scale ≤ x * y ∧
    x * y ≤ (((a.hi * b.hi + scale - 1) / scale : ℕ) : ℚ) / scale
  constructor
  · have hFloor := div_le_div_of_nonneg_right (floor_bound (a.lo * b.lo)) scale_pos.le
    rw [Nat.cast_mul, div_div, ← div_mul_div_comm] at hFloor
    exact hFloor.trans (mul_le_mul hx.1 hy.1 (div_nonneg (Nat.cast_nonneg _) scale_pos.le) hx.nonneg)
  · have hCeil := div_le_div_of_nonneg_right (ceil_bound (a.hi * b.hi)) scale_pos.le
    rw [Nat.cast_mul, div_div, ← div_mul_div_comm] at hCeil
    exact (mul_le_mul hx.2 hy.2 hy.nonneg (div_nonneg (Nat.cast_nonneg _) scale_pos.le)).trans hCeil

structure ExactState where
  q : ℚ
  w : ℚ
  x0 : ℚ
  x1 : ℚ
  x2 : ℚ
  x3 : ℚ
  cost : ℚ

def ExactState.initial : ExactState :=
  let p : ℚ := 1 / 16
  let t := (1 - p) * (1 - p)
  let u := 1 - t
  let w := t * t
  ⟨(t + t) * u, w, w * u * u * u, (w + w + w) * t * u * u,
    (w + w + w) * w * u, w * w * t, p⟩

/-- Clipped differences allow the certificate to be proved purely
arithmetically. In the probability instance all these differences are
already nonnegative, so clipping has no effect. -/
def ExactState.step (s : ExactState) : ExactState :=
  let a := s.q + s.w
  let b := s.q * a + s.w * a * a
  let c := s.q * b + s.w * b * b
  let d := max 0 (b - c)
  let cost := s.cost + s.x0 + s.x1 * max 0 (1 - a) +
    s.x2 * max 0 (1 - a * a) + s.x3 * max 0 (1 - a * a * a)
  ⟨s.q + (s.w + s.w) * d, s.w * c,
    s.x2 * d * d + s.x3 * d * d * d,
    c * ((s.x2 + s.x2) * d + (s.x3 + s.x3 + s.x3) * d * d),
    c * c * (s.x2 + (s.x3 + s.x3 + s.x3) * d), c * c * c * s.x3, cost⟩

def ExactState.run : ℕ → ExactState
  | 0 => ExactState.initial
  | t + 1 => (ExactState.run t).step

def ExactState.total (s : ExactState) : ℚ := s.cost + s.x0 + s.x1 + s.x2 + s.x3

private structure StateEncloses (b : State) (s : ExactState) : Prop where
  q : Encloses b.q s.q
  w : Encloses b.w s.w
  x0 : Encloses b.x0 s.x0
  x1 : Encloses b.x1 s.x1
  x2 : Encloses b.x2 s.x2
  x3 : Encloses b.x3 s.x3
  cost : Encloses b.cost s.cost

private theorem initial_sound : StateEncloses start ExactState.initial := by
  constructor <;> norm_num [Encloses, start, ExactState.initial, scale, one, twice, triple,
    HAdd.hAdd, HSub.hSub, HMul.hMul, Add.add, Sub.sub, Mul.mul]

private theorem step_sound {b : State} {s : ExactState} (h : StateEncloses b s) :
    StateEncloses (step b) s.step := by
  have ha := enclosure_add h.q h.w
  have hb := enclosure_add (enclosure_mul h.q ha) (enclosure_mul (enclosure_mul h.w ha) ha)
  have hc := enclosure_add (enclosure_mul h.q hb) (enclosure_mul (enclosure_mul h.w hb) hb)
  have hd := enclosure_sub hb hc
  have hx2' := enclosure_add h.x2 h.x2
  have hx3' := enclosure_add (enclosure_add h.x3 h.x3) h.x3
  have ha2 := enclosure_mul ha ha
  have ha3 := enclosure_mul ha2 ha
  have hCost := enclosure_add
    (enclosure_add (enclosure_add (enclosure_add h.cost h.x0)
      (enclosure_mul h.x1 (enclosure_sub enclosure_one ha)))
      (enclosure_mul h.x2 (enclosure_sub enclosure_one ha2)))
    (enclosure_mul h.x3 (enclosure_sub enclosure_one ha3))
  exact ⟨enclosure_add h.q (enclosure_mul (enclosure_add h.w h.w) hd), enclosure_mul h.w hc,
    enclosure_add (enclosure_mul (enclosure_mul h.x2 hd) hd)
      (enclosure_mul (enclosure_mul (enclosure_mul h.x3 hd) hd) hd),
    enclosure_mul hc (enclosure_add (enclosure_mul hx2' hd) (enclosure_mul (enclosure_mul hx3' hd) hd)),
    enclosure_mul (enclosure_mul hc hc) (enclosure_add h.x2 (enclosure_mul hx3' hd)),
    enclosure_mul (enclosure_mul (enclosure_mul hc hc) hc) h.x3, hCost⟩

private theorem run_sound (t : ℕ) : StateEncloses (run t) (ExactState.run t) := by
  induction t with
  | zero => exact initial_sound
  | succ t ih => exact step_sound ih

theorem total_sound (t : ℕ) : Encloses (total (run t)) (ExactState.run t).total := by
  have h := run_sound t
  exact enclosure_add (enclosure_add (enclosure_add (enclosure_add h.cost h.x0) h.x1) h.x2) h.x3

/-- The exact rational recurrence satisfies the claimed inequality after 20
rounds. The transfer from residual graph probabilities to the recurrence
is a separate obligation. -/
theorem exact_twenty_round_bound : (ExactState.run 20).total < (2999 : ℚ) / 10000 := by
  have hBound : ((total (run 20)).hi : ℚ) / scale ≤ (297903555435 : ℚ) / 10 ^ 12 := by
    apply (div_le_div_iff₀ scale_pos (by positivity : (0 : ℚ) < 10 ^ 12)).mpr
    have h := certificate.1
    rw [Nat.mul_comm] at h
    exact_mod_cast h
  exact ((total_sound 20).2.trans hBound).trans_lt (by norm_num)

private theorem round_bounds (s : ExactState) (hq : 0 ≤ s.q) (hw : 0 < s.w)
    (hTotal : s.q + s.w ≤ 1) :
    let a := s.q + s.w
    let b := s.q * a + s.w * a * a
    let c := s.q * b + s.w * b * b
    0 < a ∧ a ≤ 1 ∧ 0 < b ∧ b ≤ a ∧ 0 < c ∧ c ≤ b := by
  let a := s.q + s.w
  let b := s.q * a + s.w * a * a
  let c := s.q * b + s.w * b * b
  have ha : 0 < a := add_pos_of_nonneg_of_pos hq hw
  have ha2 : a * a ≤ a := mul_le_of_le_one_right ha.le hTotal
  have hb : 0 < b := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg hq ha.le) (mul_pos (mul_pos hw ha) ha)
  have hwBound : s.w * (a * a) ≤ s.w * a := mul_le_mul_of_nonneg_left ha2 hw.le
  have hba : b ≤ a := by
    calc
      b = s.q * a + s.w * (a * a) := by simp only [b, mul_assoc]
      _ ≤ s.q * a + s.w * a := add_le_add (le_refl (s.q * a)) hwBound
      _ = a * a := (add_mul s.q s.w a).symm
      _ ≤ a := ha2
  have hb2 : b * b ≤ b := mul_le_of_le_one_right hb.le (hba.trans hTotal)
  have hc : 0 < c := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg hq hb.le) (mul_pos (mul_pos hw hb) hb)
  have hwbBound : s.w * (b * b) ≤ s.w * b := mul_le_mul_of_nonneg_left hb2 hw.le
  have hcb : c ≤ b := by
    calc
      c = s.q * b + s.w * (b * b) := by simp only [c, mul_assoc]
      _ ≤ s.q * b + s.w * b := add_le_add (le_refl (s.q * b)) hwbBound
      _ = a * b := (add_mul s.q s.w b).symm
      _ ≤ b := mul_le_of_le_one_left hb.le hTotal
  exact ⟨ha, hTotal, hb, hba, hc, hcb⟩

private theorem run_offspring (t : ℕ) :
    let s := ExactState.run t
    0 ≤ s.q ∧ 0 < s.w ∧ s.q + s.w ≤ 1 := by
  induction t with
  | zero => norm_num [ExactState.run, ExactState.initial]
  | succ t ih =>
    let s := ExactState.run t
    obtain ⟨hq, hw, hTotal⟩ := ih
    let a := s.q + s.w
    let b := s.q * a + s.w * a * a
    let c := s.q * b + s.w * b * b
    let d := b - c
    obtain ⟨_, _, _, _, hc, hcb⟩ := round_bounds s hq hw hTotal
    have hd : 0 ≤ d := sub_nonneg.mpr hcb
    change 0 ≤ s.q + (s.w + s.w) * max 0 d ∧ 0 < s.w * c ∧
      s.q + (s.w + s.w) * max 0 d + s.w * c ≤ 1
    rw [max_eq_right hd]
    refine ⟨add_nonneg hq (mul_nonneg (add_nonneg hw.le hw.le) hd), mul_pos hw hc, ?_⟩
    have hMass : (s.q + (s.w + s.w) * d + s.w * c) * c + (s.q * d + s.w * d * d) = c := by
      calc
        _ = s.q * b + s.w * b * b := by dsimp only [d]; ring
        _ = c := rfl
    have hOther : 0 ≤ s.q * d + s.w * d * d := by positivity
    apply le_of_mul_le_mul_right _ hc
    rw [one_mul]
    linarith

/-- Every subtraction clipped by the interval recursion is already
nonnegative along the exact orbit from the specified initial law. -/
theorem run_subtractions_nonneg (t : ℕ) :
    let s := ExactState.run t
    let a := s.q + s.w
    let b := s.q * a + s.w * a * a
    let c := s.q * b + s.w * b * b
    0 ≤ b - c ∧ 0 ≤ 1 - a ∧ 0 ≤ 1 - a * a ∧ 0 ≤ 1 - a * a * a := by
  let s := ExactState.run t
  obtain ⟨hq, hw, hTotal⟩ := run_offspring t
  obtain ⟨ha, ha1, _, _, _, hcb⟩ := round_bounds s hq hw hTotal
  have ha2 := mul_le_of_le_one_right ha.le ha1
  have ha3 := mul_le_of_le_one_right (mul_nonneg ha.le ha.le) ha1
  exact ⟨sub_nonneg.mpr hcb, sub_nonneg.mpr ha1, sub_nonneg.mpr (ha2.trans ha1),
    sub_nonneg.mpr ((ha3.trans ha2).trans ha1)⟩

end LeafCost
