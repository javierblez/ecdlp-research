import Mathlib.Tactic

/-!
# T-9263 (`ECDLP.R420J0.H2`): 6-twist order partition and mod-3 splitting

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R420J0

/-- Eisenstein norm `p(a,b) = a^2 - a*b + b^2`. -/
def twP {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 - a * b + b ^ 2

/-- Unit-orbit trace `t0 = 2a - b`. -/
def twT0 {R : Type*} [CommRing R] (a b : R) : R := 2 * a - b

/-- Unit-orbit trace `t1 = a + b`. -/
def twT1 {R : Type*} [CommRing R] (a b : R) : R := a + b

/-- Unit-orbit trace `t2 = -a + 2b`. -/
def twT2 {R : Type*} [CommRing R] (a b : R) : R := -a + 2 * b

/-- Six twist orders `N_k = p + 1 - s_k` with traces
`(t0, t1, t2, -t0, -t1, -t2)`. -/
def twN0 {R : Type*} [CommRing R] (a b : R) : R := twP a b + 1 - twT0 a b
def twN1 {R : Type*} [CommRing R] (a b : R) : R := twP a b + 1 - twT1 a b
def twN2 {R : Type*} [CommRing R] (a b : R) : R := twP a b + 1 - twT2 a b
def twN3 {R : Type*} [CommRing R] (a b : R) : R := twP a b + 1 + twT0 a b
def twN4 {R : Type*} [CommRing R] (a b : R) : R := twP a b + 1 + twT1 a b
def twN5 {R : Type*} [CommRing R] (a b : R) : R := twP a b + 1 + twT2 a b

/-- **`ECDLP.R420J0.H2`**: over any commutative ring, the six twist
orders satisfy the even/odd partition sums and exact mod-3 splitting
difference identities. -/
theorem H2 {R : Type*} [CommRing R] :
    ∀ a b : R,
      twN0 a b + twN2 a b + twN4 a b = 3 * (twP a b + 1) ∧
      twN1 a b + twN3 a b + twN5 a b = 3 * (twP a b + 1) ∧
      twN0 a b - twN2 a b = 3 * (b - a) ∧
      twN2 a b - twN4 a b = -3 * b ∧
      twN4 a b - twN0 a b = 3 * a ∧
      twN1 a b - twN3 a b = -3 * a ∧
      twN3 a b - twN5 a b = 3 * (a - b) ∧
      twN5 a b - twN1 a b = 3 * b := by
  intro a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [twP, twT0, twT1, twT2, twN0, twN1, twN2, twN3, twN4, twN5] <;>
    ring

end ECDLP.R420J0
