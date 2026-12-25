import Mathlib.Tactic

/-!
# T-9192 (`ECDLP.R418J0.H1`): KSS18 D=-3 CM norm and cofactor factorization

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.

For `p_3(w) = 3 p(7w)`, `t(w) = 343 w^4 + 16 w + 1`,
`r(w) = 343 w^6 + 37 w^3 + 1`, and
`y_3(w) = 1715 w^4 + 686 w^3 + 94 w + 37`, we prove
`4 p_3(w) - 3 t(w)^2 = y_3(w)^2` and
`p_3(w) + 3 - 3 t(w) = 343 (7 w^2 + 5 w + 1) r(w)`.
-/

namespace ECDLP.R418J0

/-- KSS18 polynomial `p_3(w) = 3 p(7w)`. -/
def kssP3 {R : Type*} [CommRing R] (w : R) : R :=
  823543 * w ^ 8 + 588245 * w ^ 7 + 117649 * w ^ 6 +
    88837 * w ^ 5 + 64484 * w ^ 4 + 12691 * w ^ 3 +
    2401 * w ^ 2 + 1763 * w + 343

/-- KSS18 trace polynomial `t(w) = 343 w^4 + 16 w + 1`. -/
def kssT {R : Type*} [CommRing R] (w : R) : R :=
  343 * w ^ 4 + 16 * w + 1

/-- KSS18 prime subgroup polynomial `r(w) = 343 w^6 + 37 w^3 + 1`. -/
def kssR {R : Type*} [CommRing R] (w : R) : R :=
  343 * w ^ 6 + 37 * w ^ 3 + 1

/-- KSS18 CM norm polynomial `y_3(w) = 1715 w^4 + 686 w^3 + 94 w + 37`. -/
def kssY3 {R : Type*} [CommRing R] (w : R) : R :=
  1715 * w ^ 4 + 686 * w ^ 3 + 94 * w + 37

/-- **`ECDLP.R418J0.H1`**: over any commutative ring and for all `w`:
1. `4 p_3(w) - 3 t(w)^2 = y_3(w)^2`;
2. `p_3(w) + 3 - 3 t(w) = 343 (7 w^2 + 5 w + 1) r(w)`. -/
theorem H1 {R : Type*} [CommRing R] :
    ∀ w : R,
      4 * kssP3 w - 3 * kssT w ^ 2 = kssY3 w ^ 2 ∧
      kssP3 w + 3 - 3 * kssT w =
        343 * (7 * w ^ 2 + 5 * w + 1) * kssR w := by
  intro w
  constructor
  · simp only [kssP3, kssT, kssY3]
    ring
  · simp only [kssP3, kssT, kssR]
    ring

end ECDLP.R418J0
