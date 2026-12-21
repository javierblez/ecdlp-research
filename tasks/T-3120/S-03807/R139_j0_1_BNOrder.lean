import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R139_j0.1: Barreto-Naehrig Group Order & D = -3 CM Discriminant Identity
Over any commutative ring `R`, the BN polynomials `p(u)`, `t(u)`, `n(u)` satisfy
`p(u) + 1 - t(u) = n(u)` and `4 * p(u) = t(u)^2 + 3 * (6*u^2 + 4*u + 1)^2`.
-/

theorem bn_order_from_trace {R : Type*} [CommRing R] (u : R) :
    ((36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1) + 1 - (6 * u ^ 2 + 1) =
      36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1) ∧
    (4 * (36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1) =
      (6 * u ^ 2 + 1) ^ 2 + 3 * (6 * u ^ 2 + 4 * u + 1) ^ 2) := by
  exact ⟨by ring, by ring⟩
