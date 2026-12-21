import Mathlib.Tactic.NormNum

namespace B22A_2

def p41417 : ℤ := (2 ^ 207) ^ 2 - 17
def r41417 : ℤ := 2 ^ 205 * 2 ^ 206 - 33364140863755142520810177694098385178984727200411208589594759
def x34_41417 : ℤ := 0x1a334905141443300218c0631c326e5fcd46369f44c03ec7f57ff35498a4ab4d6d6ba111301a73faa8537c64c4fd3812f3cbc595

/-- Machine-checked 414-bit SafeCurves `Curve41417` (`x^2 + y^2 = 1 + 3617*x^2*y^2` over `p = 2^414 - 17`):
    `p % 4 = 3`, concrete Edwards point `(x34, 34)` on-curve, and strict cofactor-8 Hasse bound. -/
theorem safecurves_curve41417_cert :
    p41417 % 4 = 3 ∧
    (x34_41417 ^ 2 + 34 ^ 2 - (1 + 3617 * x34_41417 ^ 2 * 34 ^ 2)) % p41417 = 0 ∧
    (p41417 + 1 - 8 * r41417) ^ 2 < 4 * p41417 := by
  unfold p41417 r41417 x34_41417
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end B22A_2
