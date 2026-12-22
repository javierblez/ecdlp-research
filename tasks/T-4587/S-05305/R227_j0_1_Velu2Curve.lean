import Mathlib.Tactic

namespace Velu2IsogenyCurve

theorem velu_2isogeny_codomain {R : Type*} [CommRing R]
    (a b x y : R) (hon : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    let U := x ^ 2 + a * x + b
    let V := x ^ 2 - b
    y ^ 2 * V ^ 2 = x * (U ^ 3 - 2 * a * x * U ^ 2 + (a ^ 2 - 4 * b) * x ^ 2 * U) := by
  dsimp only
  linear_combination (x ^ 2 - b) ^ 2 * hon

end Velu2IsogenyCurve
