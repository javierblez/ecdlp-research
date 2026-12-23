import Mathlib.Tactic

namespace ECDLP.R353J0

/-- Barreto-Naehrig base-field polynomial `p(u)`. -/
def bnP (u : ℤ) : ℤ :=
  36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

/-- Barreto-Naehrig Frobenius trace polynomial `t(u)`. -/
def bnT (u : ℤ) : ℤ :=
  6 * u ^ 2 + 1

/-- CM norm coordinate `v(u) = 6u^2 + 4u + 1`. -/
def bnV (u : ℤ) : ℤ :=
  6 * u ^ 2 + 4 * u + 1

/-- Barreto-Naehrig subgroup-order polynomial `r(u)`. -/
def bnR (u : ℤ) : ℤ :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- Explicit quotient `Phi_12(p(u)) / r(u)`. -/
def bnPhiQuot (u : ℤ) : ℤ :=
  46656 * u ^ 12 + 139968 * u ^ 11 + 241056 * u ^ 10 +
  272160 * u ^ 9 + 225504 * u ^ 8 + 138672 * u ^ 7 +
  65448 * u ^ 6 + 23112 * u ^ 5 + 6264 * u ^ 4 +
  1188 * u ^ 3 + 174 * u ^ 2 + 6 * u + 1

/-- The BN order relation `p(u) + 1 - t(u) = r(u)`. -/
theorem bn_order_relation (u : ℤ) :
    bnP u + 1 - bnT u = bnR u := by
  unfold bnP bnT bnR
  ring

/-- The BN CM norm identity `4 p(u) = t(u)^2 + 3 v(u)^2`. -/
theorem bn_cm_norm (u : ℤ) :
    4 * bnP u = bnT u ^ 2 + 3 * bnV u ^ 2 := by
  unfold bnP bnT bnV
  ring

/-- The cyclotomic divisibility `r(u) | (p(u)^4 - p(u)^2 + 1)`, with
explicit quotient `bnPhiQuot`. -/
theorem bn_phi12_dvd (u : ℤ) :
    bnR u ∣ bnP u ^ 4 - bnP u ^ 2 + 1 := by
  refine ⟨bnPhiQuot u, ?_⟩
  unfold bnP bnR bnPhiQuot
  ring

/-- `ECDLP.R353J0.H1`: BN order relation, CM norm identity, and explicit
cyclotomic divisibility over the integers. -/
theorem H1 (u : ℤ) :
    bnP u + 1 - bnT u = bnR u ∧
    4 * bnP u = bnT u ^ 2 + 3 * bnV u ^ 2 ∧
    bnR u ∣ (bnP u ^ 4 - bnP u ^ 2 + 1) := by
  exact ⟨bn_order_relation u, bn_cm_norm u, bn_phi12_dvd u⟩

end ECDLP.R353J0
