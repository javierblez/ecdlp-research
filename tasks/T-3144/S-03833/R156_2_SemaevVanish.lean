import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R156.2: Exact Collapse of Semaev f_3(x, x, X3) to the Doubling x-Coordinate Formula
Over any commutative ring `R`, `f_3(x, x, X3) = -4*(x^3 + a*x + b)*X3 + (x^2 - a)^2 - 8*b*x`.
-/

def semaevF3 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 +
    ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2))

theorem semaev_f3_doubling_root {R : Type*} [CommRing R] (a b x x3 : R) :
    semaevF3 a b x x x3 = -4 * (x ^ 3 + a * x + b) * x3 + (x ^ 2 - a) ^ 2 - 8 * b * x := by
  unfold semaevF3
  ring
