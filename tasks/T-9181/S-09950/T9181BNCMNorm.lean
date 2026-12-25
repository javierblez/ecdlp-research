import Mathlib.Tactic

/-!
# T-9181 (`ECDLP.R417J0.H1`): Barreto-Naehrig `D = -3` CM norm identities and quadratic-twist `3`-divisibility

Standalone zero-sorry Lean 4 + Mathlib formalization over arbitrary commutative rings `[CommRing R]`.
-/

namespace ECDLP.R417J0

section BNCMNorm

/-- Barreto-Naehrig base-field prime polynomial `p(u) = 36u^4 + 36u^3 + 24u^2 + 6u + 1`. -/
def bnP {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

/-- Barreto-Naehrig Frobenius trace polynomial `t(u) = 6u^2 + 1`. -/
def bnT {R : Type*} [CommRing R] (u : R) : R :=
  6 * u ^ 2 + 1

/-- Barreto-Naehrig prime group-order polynomial `r(u) = 36u^4 + 36u^3 + 18u^2 + 6u + 1`. -/
def bnR {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- Barreto-Naehrig `D = -3` CM parameter `y(u) = 6u^2 + 4u + 1`. -/
def bnY {R : Type*} [CommRing R] (u : R) : R :=
  6 * u ^ 2 + 4 * u + 1

/-- Quadratic-twist cofactor quotient `q_tw(u) = 12u^4 + 12u^3 + 10u^2 + 2u + 1`. -/
def bnTwQ {R : Type*} [CommRing R] (u : R) : R :=
  12 * u ^ 4 + 12 * u ^ 3 + 10 * u ^ 2 + 2 * u + 1

/-- Eisenstein Frobenius coordinate `a(u) = 6u^2 + 2u + 1` (so `2a - y = t`). -/
def bnA {R : Type*} [CommRing R] (u : R) : R :=
  6 * u ^ 2 + 2 * u + 1

/-- Eisenstein integer norm `N(a, b) = a^2 - a*b + b^2`. -/
def eisenNorm {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 - a * b + b ^ 2

/-- Identity 1: `r(u) = p(u) + 1 - t(u)`. -/
theorem bn_order_identity {R : Type*} [CommRing R] (u : R) :
    bnR u = bnP u + 1 - bnT u := by
  unfold bnR bnP bnT
  ring

/-- Identity 2: `D = -3` CM norm `4*p(u) - t(u)^2 = 3*y(u)^2`. -/
theorem bn_cm_norm_p {R : Type*} [CommRing R] (u : R) :
    4 * bnP u - bnT u ^ 2 = 3 * bnY u ^ 2 := by
  unfold bnP bnT bnY
  ring

/-- Identity 3: Shifted CM norm `(t(u) - 2)^2 + 3*y(u)^2 = 4*r(u)`. -/
theorem bn_cm_norm_r {R : Type*} [CommRing R] (u : R) :
    (bnT u - 2) ^ 2 + 3 * bnY u ^ 2 = 4 * bnR u := by
  unfold bnT bnY bnR
  ring

/-- Identity 4: Quadratic-twist `3`-divisibility `p(u) + 1 + t(u) = 3 * q_tw(u)`. -/
theorem bn_twist_three_div {R : Type*} [CommRing R] (u : R) :
    bnP u + 1 + bnT u = 3 * bnTwQ u := by
  unfold bnP bnT bnTwQ
  ring

/-- Exact Eisenstein Frobenius norm representation: `N(a(u), y(u)) = p(u)`, `N(a(u) - 1, y(u)) = r(u)`,
    `2*a(u) - y(u) = t(u)`, and `N(a(u) + 1, y(u)) = p(u) + 1 + t(u) = 3 * q_tw(u)`. -/
theorem bn_eisenstein_frobenius {R : Type*} [CommRing R] (u : R) :
    eisenNorm (bnA u) (bnY u) = bnP u ∧
    eisenNorm (bnA u - 1) (bnY u) = bnR u ∧
    2 * bnA u - bnY u = bnT u ∧
    eisenNorm (bnA u + 1) (bnY u) = 3 * bnTwQ u := by
  unfold eisenNorm bnA bnY bnP bnR bnT bnTwQ
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Curve + quadratic-twist order sum `r(u) + (p(u) + 1 + t(u)) = 2*(p(u) + 1)`. -/
theorem bn_twist_order_sum {R : Type*} [CommRing R] (u : R) :
    bnR u + (bnP u + 1 + bnT u) = 2 * (bnP u + 1) := by
  unfold bnR bnP bnT
  ring

/-- Integer divisibility corollary over `ℤ`: `3 ∣ (bnP u + 1 + bnT u)`. -/
theorem bn_twist_three_dvd_int (u : ℤ) :
    (3 : ℤ) ∣ (bnP u + 1 + bnT u) := by
  exact ⟨bnTwQ u, bn_twist_three_div u⟩

/--
**`ECDLP.R417J0.H1`**: Bundled universal Barreto-Naehrig `D = -3` CM norm and quadratic-twist
`3`-divisibility theorem over an arbitrary commutative ring `[CommRing R]`.
-/
theorem H1 {R : Type*} [CommRing R] (u : R) :
    bnR u = bnP u + 1 - bnT u ∧
    4 * bnP u - bnT u ^ 2 = 3 * bnY u ^ 2 ∧
    (bnT u - 2) ^ 2 + 3 * bnY u ^ 2 = 4 * bnR u ∧
    bnP u + 1 + bnT u = 3 * (12 * u ^ 4 + 12 * u ^ 3 + 10 * u ^ 2 + 2 * u + 1) := by
  refine ⟨bn_order_identity u, bn_cm_norm_p u, bn_cm_norm_r u, ?_⟩
  simpa [bnTwQ] using bn_twist_three_div u

end BNCMNorm

end ECDLP.R417J0
