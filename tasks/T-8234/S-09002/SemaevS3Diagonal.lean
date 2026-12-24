import Mathlib.Tactic

/-!
# T-8234 companion: Semaev `f_3(x,x,x3)` diagonal degeneration and doubling

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R360`
proving `ECDLP.R360.H3`: the diagonal degeneration
`f_3(x, x, x3) = ((x^2 - a)^2 - 8*b*x) - 4*(x^3 + a*x + b)*x3` for all
integers `a, b, x, x3`, recovering the Brier-Joye general point-doubling
numerator on `E_{a,b}: y^2 = x^3 + a*x + b`.
-/

namespace ECDLP.R360

/-- Semaev's general 3rd summation polynomial for `E_{a,b}`. -/
def semaev3 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
    2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 +
    ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2))

/-- **T-8234 target theorem `ECDLP.R360.H3`**: exact diagonal degeneration
over `ℤ`. -/
theorem H3 (a b x x3 : ℤ) :
    semaev3 a b x x x3 =
      ((x ^ 2 - a) ^ 2 - 8 * b * x) - 4 * (x ^ 3 + a * x + b) * x3 := by
  dsimp only [semaev3]
  ring

/-- Commutative-ring version of the diagonal degeneration. -/
theorem H3_comm_ring {R : Type*} [CommRing R] (a b x x3 : R) :
    semaev3 a b x x x3 =
      ((x ^ 2 - a) ^ 2 - 8 * b * x) - 4 * (x ^ 3 + a * x + b) * x3 := by
  dsimp only [semaev3]
  ring

/-- On any point `(x,y)` of `E_{a,b}` with `y != 0`, the diagonal polynomial
`f_3(x,x,x_dbl)` vanishes at the Brier-Joye doubling abscissa
`x_dbl = ((x^2 - a)^2 - 8*b*x) / (4*(x^3 + a*x + b))`. -/
theorem semaev3_diag_vanishing_on_doubling {F : Type*} [Field F]
    (a b x y : F) (h2 : (2 : F) ≠ 0) (hy : y ≠ 0)
    (hE : y ^ 2 = x ^ 3 + a * x + b) :
    semaev3 a b x x (((x ^ 2 - a) ^ 2 - 8 * b * x) / (4 * (x ^ 3 + a * x + b))) = 0 := by
  have h4 : (4 : F) ≠ 0 := by
    have h : (4 : F) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2 h2
  have hD : x ^ 3 + a * x + b ≠ 0 := by
    rw [← hE]
    exact pow_ne_zero 2 hy
  have hden : 4 * (x ^ 3 + a * x + b) ≠ 0 := mul_ne_zero h4 hD
  rw [H3_comm_ring]
  have hcancel : 4 * (x ^ 3 + a * x + b) *
      (((x ^ 2 - a) ^ 2 - 8 * b * x) / (4 * (x ^ 3 + a * x + b))) =
      (x ^ 2 - a) ^ 2 - 8 * b * x := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hden]
  rw [sub_eq_zero]
  exact hcancel.symm

end ECDLP.R360
