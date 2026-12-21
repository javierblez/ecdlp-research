import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R156.3: Semaev f_3(0, X2, X3) Specialization
Over any commutative ring `R`, specializing `X1 = 0` in Semaev's 3rd summation
polynomial gives `x2^2*x3^2 - 2*(a*x2 + 2*b)*x3 + (a^2 - 4*b*x2)`.
-/

def semaevF3 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 +
    ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2))

theorem semaev_f3_zero_spec {R : Type*} [CommRing R] (a b x2 x3 : R) :
    semaevF3 a b 0 x2 x3 =
      x2 ^ 2 * x3 ^ 2 - 2 * (a * x2 + 2 * b) * x3 + (a ^ 2 - 4 * b * x2) := by
  unfold semaevF3
  ring
