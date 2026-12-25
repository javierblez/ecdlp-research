import Mathlib.Tactic

/-!
# T-9264 (`ECDLP.R420J0.H3`): quadratic-twist pair sums and CM-equivariant sextic isomorphism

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

/-- **`ECDLP.R420J0.H3`**: over any commutative ring:
1. quadratic-twist paired product sum `N0 N3 + N1 N4 + N2 N5 = 3(p^2+1)`;
2. order-square sum `sum_{k=0}^5 N_k^2 = 6(p^2 + 4p + 1)`;
3. sextic twist isomorphism polynomial identities
   `(u^3 y)^2 - ((u^2 x)^3 + u^6 B) = u^6 (y^2 - (x^3+B))`
   and `u^2 (beta x) = beta (u^2 x)`. -/
theorem H3 {R : Type*} [CommRing R] :
    (∀ a b : R,
      twN0 a b * twN3 a b + twN1 a b * twN4 a b +
          twN2 a b * twN5 a b =
        3 * (twP a b ^ 2 + 1) ∧
      twN0 a b ^ 2 + twN1 a b ^ 2 + twN2 a b ^ 2 +
          twN3 a b ^ 2 + twN4 a b ^ 2 + twN5 a b ^ 2 =
        6 * (twP a b ^ 2 + 4 * twP a b + 1)) ∧
    (∀ u x y B : R,
      (u ^ 3 * y) ^ 2 - ((u ^ 2 * x) ^ 3 + u ^ 6 * B) =
        u ^ 6 * (y ^ 2 - (x ^ 3 + B))) ∧
    (∀ u beta x : R, u ^ 2 * (beta * x) = beta * (u ^ 2 * x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    constructor
    · simp only [twP, twT0, twT1, twT2, twN0, twN1, twN2, twN3, twN4, twN5]
      ring
    · simp only [twP, twT0, twT1, twT2, twN0, twN1, twN2, twN3, twN4, twN5]
      ring
  · intro u x y B
    ring
  · intro u beta x
    ring

end ECDLP.R420J0
