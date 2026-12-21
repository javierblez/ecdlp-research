import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R149_j0.2: GLV 2D Unimodular Cramer Projection Identity
Over any commutative ring `R`, `(b2*k)*a1 + (-b1*k)*a2 = (a1*b2 - b1*a2)*k`
and `(b2*k)*b1 + (-b1*k)*b2 = 0`.
-/

theorem glv_cramer_projection {R : Type*} [CommRing R] (a1 b1 a2 b2 k : R) :
    ((b2 * k) * a1 + (-b1 * k) * a2 = (a1 * b2 - b1 * a2) * k) ∧
    ((b2 * k) * b1 + (-b1 * k) * b2 = 0) := by
  constructor <;> ring
