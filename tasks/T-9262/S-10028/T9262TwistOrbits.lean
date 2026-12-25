import Mathlib.Tactic

/-!
# T-9262 (`ECDLP.R420J0.H1`): Eisenstein unit-orbit trace power-sums and D=-3 CM norms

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

/-- **`ECDLP.R420J0.H1`**: over any commutative ring:
1. `t0 + t2 = t1`;
2. `t0^2 + t1^2 + t2^2 = 6 p`;
3. `t0^4 + t1^4 + t2^4 = 18 p^2`;
4. `4 p - t0^2 = 3 b^2`;
5. `4 p - t1^2 = 3 (a - b)^2`;
6. `4 p - t2^2 = 3 a^2`. -/
theorem H1 {R : Type*} [CommRing R] :
    ∀ a b : R,
      twT0 a b + twT2 a b = twT1 a b ∧
      twT0 a b ^ 2 + twT1 a b ^ 2 + twT2 a b ^ 2 = 6 * twP a b ∧
      twT0 a b ^ 4 + twT1 a b ^ 4 + twT2 a b ^ 4 = 18 * twP a b ^ 2 ∧
      4 * twP a b - twT0 a b ^ 2 = 3 * b ^ 2 ∧
      4 * twP a b - twT1 a b ^ 2 = 3 * (a - b) ^ 2 ∧
      4 * twP a b - twT2 a b ^ 2 = 3 * a ^ 2 := by
  intro a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [twP, twT0, twT1, twT2] <;> ring

end ECDLP.R420J0
