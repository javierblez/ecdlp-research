import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R119.3: Algebraic Vanishing of Semaev's 3rd Summation Polynomial on Collinear j = 0 Triples
Over any commutative ring `R`, if `P1 = (x1, y1)` and `P2 = (x2, y2)` lie on `y^2 = x^3 + b`
and `x3` satisfies the chord-addition equation
`(x1 - x2)^2 * x3 = (y2 - y1)^2 - (x1 + x2) * (x1 - x2)^2`,
then `(x1 - x2)^2 * semaevF3 b x1 x2 x3 = 0`.
-/

def semaevF3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * (x1 * x2) + 2 * b) * x3 +
    ((x1 * x2) ^ 2 - 4 * b * (x1 + x2))

theorem semaev_f3_collinear_vanishes
    {R : Type*} [CommRing R] (b x1 y1 x2 y2 x3 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + b)
    (hchord : (x1 - x2) ^ 2 * x3 = (y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2) :
    (x1 - x2) ^ 2 * semaevF3 b x1 x2 x3 = 0 := by
  have hD : (x1 - x2) ^ 2 * x3 - ((x1 + x2) * (x1 * x2) + 2 * b) = -2 * y1 * y2 := by
    rw [hchord]
    calc (y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2 - ((x1 + x2) * (x1 * x2) + 2 * b)
        = y1 ^ 2 + y2 ^ 2 - 2 * y1 * y2 - (x1 ^ 3 + x2 ^ 3 + 2 * b) := by ring
      _ = (x1 ^ 3 + b) + (x2 ^ 3 + b) - 2 * y1 * y2 - (x1 ^ 3 + x2 ^ 3 + 2 * b) := by rw [h1, h2]
      _ = -2 * y1 * y2 := by ring
  have hsq : ((x1 - x2) ^ 2 * x3 - ((x1 + x2) * (x1 * x2) + 2 * b)) ^ 2 =
      4 * (x1 ^ 3 + b) * (x2 ^ 3 + b) := by
    rw [hD]
    calc (-2 * y1 * y2) ^ 2 = 4 * y1 ^ 2 * y2 ^ 2 := by ring
      _ = 4 * (x1 ^ 3 + b) * (x2 ^ 3 + b) := by rw [h1, h2]
  unfold semaevF3
  calc (x1 - x2) ^ 2 * ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * (x1 * x2) + 2 * b) * x3 +
        ((x1 * x2) ^ 2 - 4 * b * (x1 + x2)))
      = ((x1 - x2) ^ 2 * x3 - ((x1 + x2) * (x1 * x2) + 2 * b)) ^ 2 -
        4 * (x1 ^ 3 + b) * (x2 ^ 3 + b) := by ring
    _ = 4 * (x1 ^ 3 + b) * (x2 ^ 3 + b) - 4 * (x1 ^ 3 + b) * (x2 ^ 3 + b) := by rw [hsq]
    _ = 0 := by ring
