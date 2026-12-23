
/-! Outward rounding for the cubic leaf recurrence.
Each Box stores integer endpoints in units of 10^(-40).
Only the finite arithmetic is formalized here.

Adapted from AlyciaBHZ and collaborators' cubic leaf certificate, licensed CC BY 4.0.
https://github.com/AlyciaBHZ/L4H-20261222-013623-A6AD-DominationBoundForCubicGraphsOfSufficientlyLargeGirth/blob/e4884564be3e92ec434ce85f7ba62862ab46970d/research/cubic-leaf-rule/LeafCost.lean
https://creativecommons.org/licenses/by/4.0/
The arithmetic and interval endpoints are retained. This version checks them under default limits.
-/
namespace LeafCost

def scale : Nat := 10^40

structure Box where
  lo : Nat
  hi : Nat

instance : Add Box := ⟨fun a b => ⟨a.lo + b.lo, a.hi + b.hi⟩⟩
instance : Sub Box := ⟨fun a b => ⟨a.lo - b.hi, a.hi - b.lo⟩⟩
instance : Mul Box := ⟨fun a b =>
  ⟨a.lo * b.lo / scale, (a.hi * b.hi + scale - 1) / scale⟩⟩

def one : Box := ⟨scale, scale⟩
def twice (v : Box) := v+v
def triple (v : Box) := v+v+v

structure State where
  q : Box
  w : Box
  x0 : Box
  x1 : Box
  x2 : Box
  x3 : Box
  cost : Box

def start : State :=
  let p : Box := ⟨scale / 16, scale / 16⟩
  let t := (one-p)*(one-p)
  let u := one-t
  let w := t*t
  ⟨twice t*u, w, w*u*u*u, triple w*t*u*u, triple w*w*u, w*w*t, p⟩

def step (s : State) : State :=
  let a := s.q+s.w
  let b := s.q*a+s.w*a*a
  let c := s.q*b+s.w*b*b
  let d := b-c
  let cost := s.cost+s.x0+s.x1*(one-a)+s.x2*(one-a*a)+s.x3*(one-a*a*a)
  ⟨s.q+twice s.w*d, s.w*c,
   s.x2*d*d+s.x3*d*d*d,
   c*(twice s.x2*d+triple s.x3*d*d),
   c*c*(s.x2+triple s.x3*d), c*c*c*s.x3, cost⟩

def run : Nat → State
  | 0 => start
  | k+1 => step (run k)

def total (s : State) : Box := s.cost+s.x0+s.x1+s.x2+s.x3

theorem certificate :
    10^12 * (total (run 20)).hi ≤ 297903555435 * scale ∧
    297903555435 * scale < 299900000000 * scale := by
  decide +kernel

end LeafCost
