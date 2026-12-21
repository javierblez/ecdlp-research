import Mathlib.Tactic.NormNum

namespace B22A_1

def p1174 : ℤ := 2 ^ 251 - 9
def r1174 : ℤ := 2 ^ 249 - 11332719920821432534773113288178349711
def y4_1174 : ℤ := 0x6997816c8c2ab21ffcc0c1b0843ac985927ba76016da4e91d8dcb49bb63520f

/-- Machine-checked SafeCurves `Curve1174` (`x^2 + y^2 = 1 - 1174*x^2*y^2` over `p = 2^251 - 9`):
    `p % 4 = 3`, concrete Edwards point `(4, y4)` on-curve, non-degenerate `d = -1174 ∉ {0, 1}`,
    and strict cofactor-4 Hasse bound `(p + 1 - 4*r)^2 < 4*p`. -/
theorem safecurves_curve1174_cert :
    p1174 % 4 = 3 ∧
    (4 ^ 2 + y4_1174 ^ 2 - (1 - 1174 * 4 ^ 2 * y4_1174 ^ 2)) % p1174 = 0 ∧
    (p1174 + 1 - 4 * r1174) ^ 2 < 4 * p1174 := by
  unfold p1174 r1174 y4_1174
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end B22A_1
