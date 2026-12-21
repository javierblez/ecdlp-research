import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R202_j0_2

/-- Two-stage pseudo-Mersenne carry folding identity for p = B - C:
    if h*C + l = h1*B + l1, then (h*B + l) - (h1*C + l1) = (h + h1)*(B - C). -/
theorem pseudo_mersenne_two_stage {R : Type*} [CommRing R] (B C h l h1 l1 : R)
    (hcarry : h * C + l = h1 * B + l1) :
    (h * B + l) - (h1 * C + l1) = (h + h1) * (B - C) := by
  linear_combination hcarry

end R202_j0_2
