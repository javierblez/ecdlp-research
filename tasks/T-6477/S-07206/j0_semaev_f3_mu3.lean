import Mathlib.Tactic

/-!
Semaev's third summation polynomial on a j = 0 curve y^2 = x^3 + b.
When w^3 = 1, scaling the three abscissae by w scales f_3 by w.
-/

/-- Semaev polynomial `f_3` for `y^2 = x^3 + b`. -/
def semaevF3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2
    - 2 * ((x1 + x2) * (x1 * x2) + 2 * b) * x3
    + (x1 * x2) ^ 2
    - 4 * b * (x1 + x2)

/-- If `w^3 = 1`, then `f_3(w x1, w x2, w x3) = w * f_3(x1, x2, x3)`. -/
theorem j0_semaev_f3_mu3 {R : Type*} [CommRing R]
    (b w x1 x2 x3 : R) (hw : w ^ 3 = 1) :
    semaevF3 b (w * x1) (w * x2) (w * x3) = w * semaevF3 b x1 x2 x3 := by
  have hw4 : w ^ 4 = w := by
    calc
      w ^ 4 = w ^ 3 * w := by ring
      _ = 1 * w := by rw [hw]
      _ = w := by ring
  simp [semaevF3]
  ring_nf
  rw [hw4]
  ring
