import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R119.2: mu_3 Complex-Multiplication Equivariance of Semaev's f_3 on j = 0 Curves
Over any commutative ring `R` with cube root of unity `w^3 = 1`, the j = 0 CM endomorphism
`(x, y) |-> (w * x, y)` acts on Semaev's 3rd summation polynomial as
`semaevF3 b (w * x1) (w * x2) (w * x3) = w * semaevF3 b x1 x2 x3`.
Consequently, every root of `f_3 = 0` generates an entire mu_3 orbit of roots, quotienting
the Weil-descent / Groebner-basis index-calculus search space by a factor of 3.
-/

def semaevF3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * (x1 * x2) + 2 * b) * x3 +
    ((x1 * x2) ^ 2 - 4 * b * (x1 + x2))

theorem semaev_f3_cm_equivariant
    {R : Type*} [CommRing R] (b x1 x2 x3 w : R) (hw : w ^ 3 = 1) :
    semaevF3 b (w * x1) (w * x2) (w * x3) = w * semaevF3 b x1 x2 x3 := by
  unfold semaevF3
  have h4 : w ^ 4 = w := by
    calc w ^ 4 = w ^ 3 * w := by ring
      _ = 1 * w := by rw [hw]
      _ = w := by ring
  calc (w * x1 - w * x2) ^ 2 * (w * x3) ^ 2 -
        2 * ((w * x1 + w * x2) * (w * x1 * (w * x2)) + 2 * b) * (w * x3) +
        ((w * x1 * (w * x2)) ^ 2 - 4 * b * (w * x1 + w * x2))
      = w ^ 4 * ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 + x2) * (x1 * x2) * x3 + (x1 * x2) ^ 2) +
        w * (-4 * b * x3 - 4 * b * (x1 + x2)) := by ring
    _ = w * ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 + x2) * (x1 * x2) * x3 + (x1 * x2) ^ 2) +
        w * (-4 * b * x3 - 4 * b * (x1 + x2)) := by rw [h4]
    _ = w * ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * (x1 * x2) + 2 * b) * x3 +
        ((x1 * x2) ^ 2 - 4 * b * (x1 + x2))) := by ring
