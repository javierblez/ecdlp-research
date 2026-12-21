import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R167_j0.2: Semaev f_3 CM Beta-Scaling Equivariance on j=0 Curves
Proves over any `CommRing R` that when `beta ^ 3 = 1`, the `j=0` Semaev 3rd
summation polynomial satisfies `f_3(beta*x1, beta*x2, beta*x3) = beta * f_3(x1, x2, x3)`.
-/

def semaevF3 {R : Type*} [CommRing R] (B x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 + x2) * (x1 * x2) * x3 + (x1 * x2) ^ 2 -
    4 * B * (x1 + x2 + x3)

theorem semaev_f3_beta_equivariant {R : Type*} [CommRing R] (B x1 x2 x3 beta : R)
    (hbeta : beta ^ 3 = 1) :
    semaevF3 B (beta * x1) (beta * x2) (beta * x3) = beta * semaevF3 B x1 x2 x3 := by
  unfold semaevF3
  have h4 : beta ^ 4 = beta := by
    calc
      beta ^ 4 = beta ^ 3 * beta := by ring
      _ = 1 * beta := by rw [hbeta]
      _ = beta := by ring
  calc
    (beta * x1 - beta * x2) ^ 2 * (beta * x3) ^ 2 -
        2 * (beta * x1 + beta * x2) * (beta * x1 * (beta * x2)) * (beta * x3) +
        (beta * x1 * (beta * x2)) ^ 2 - 4 * B * (beta * x1 + beta * x2 + beta * x3)
      = beta ^ 4 * ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 + x2) * (x1 * x2) * x3 + (x1 * x2) ^ 2) -
        beta * (4 * B * (x1 + x2 + x3)) := by ring
    _ = beta * ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 + x2) * (x1 * x2) * x3 + (x1 * x2) ^ 2) -
        beta * (4 * B * (x1 + x2 + x3)) := by rw [h4]
    _ = beta * ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 + x2) * (x1 * x2) * x3 + (x1 * x2) ^ 2 -
        4 * B * (x1 + x2 + x3)) := by ring
