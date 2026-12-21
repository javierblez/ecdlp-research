import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R173.3: 2-Modulus Bezout CRT Recombination Identity
Over any commutative ring `R`, if `m1 * u1 + m2 * u2 = 1`, then
`x = r1*(m2*u2) + r2*(m1*u1)` satisfies `x - r1 = (r2 - r1)*u1*m1`
and `x - r2 = (r1 - r2)*u2*m2`.
-/

theorem bezout_crt_recombination {R : Type*} [CommRing R] (m1 m2 u1 u2 r1 r2 : R)
    (hbez : m1 * u1 + m2 * u2 = 1) :
    ((r1 * (m2 * u2) + r2 * (m1 * u1)) - r1 = (r2 - r1) * u1 * m1) ∧
    ((r1 * (m2 * u2) + r2 * (m1 * u1)) - r2 = (r1 - r2) * u2 * m2) := by
  constructor
  · calc (r1 * (m2 * u2) + r2 * (m1 * u1)) - r1
        = (r2 - r1) * u1 * m1 + r1 * (m1 * u1 + m2 * u2 - 1) := by ring
      _ = (r2 - r1) * u1 * m1 + r1 * (1 - 1) := by rw [hbez]
      _ = (r2 - r1) * u1 * m1 := by ring
  · calc (r1 * (m2 * u2) + r2 * (m1 * u1)) - r2
        = (r1 - r2) * u2 * m2 + r2 * (m1 * u1 + m2 * u2 - 1) := by ring
      _ = (r1 - r2) * u2 * m2 + r2 * (1 - 1) := by rw [hbez]
      _ = (r1 - r2) * u2 * m2 := by ring
