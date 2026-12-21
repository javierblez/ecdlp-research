import Mathlib

namespace ShortWeierstrassJ

variable {R : Type*} [CommRing R]

/-- Cleared-denominator numerator of the short-Weierstrass j-invariant. -/
def jNum (a : R) : R := 1728 * (4 * a^3)

/-- Cleared-denominator denominator of the short-Weierstrass j-invariant. -/
def jDen (a b : R) : R := 4 * a^3 + 27 * b^2

lemma jNum_scale (u a : R) : jNum (u^4 * a) = u^12 * jNum a := by
  unfold jNum
  ring

lemma jDen_scale (u a b : R) :
    jDen (u^4 * a) (u^6 * b) = u^12 * jDen a b := by
  unfold jDen
  ring

/-- Weight-12 isomorphism invariance in cleared-denominator form. -/
theorem j_weight12_invariant (u a b : R) :
    jNum (u^4 * a) * jDen a b = jNum a * jDen (u^4 * a) (u^6 * b) := by
  unfold jNum jDen
  ring

/-- Exact j = 1728 characterization: jNum - 1728*jDen = -46656*b^2. -/
theorem j1728_characterization (a b : R) :
    jNum a - 1728 * jDen a b = -46656 * b^2 := by
  unfold jNum jDen
  ring

/-- Specialization at a = 0 (j = 0 curves y^2 = x^3 + b). -/
theorem j0_specialization (b : R) :
    jNum (0 : R) = 0 ∧ jDen (0 : R) b = 27 * b^2 := by
  constructor
  · unfold jNum
    ring
  · unfold jDen
    ring

end ShortWeierstrassJ
