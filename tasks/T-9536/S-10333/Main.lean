import Mathlib.Tactic

namespace ECDLP.R1075

variable {K : Type} [Field K]

/-- j-invariant of the short Weierstrass model y^2 = x^3 + a*x + b,
defined for parameters with 4*a^3 + 27*b^2 != 0. -/
def jInv (a b : K) : K := 1728 * (4 * a^3) / (4 * a^3 + 27 * b^2)

/-- Non-singularity preservation: under u != 0, the scaled model keeps
4*(u^4*a)^3 + 27*(u^6*b)^2 != 0 whenever 4*a^3 + 27*b^2 != 0. -/
theorem H2_nonsing (a b u : K) (hu : u ≠ 0) (h : 4 * a^3 + 27 * b^2 ≠ 0) :
    (4 * ((u^4 * a)^3) + 27 * ((u^6 * b)^2) ≠ 0) := by
  have hu12 : u^12 ≠ 0 := pow_ne_zero 12 hu
  have hden : 4 * ((u^4 * a)^3) + 27 * ((u^6 * b)^2) = u^12 * (4 * a^3 + 27 * b^2) := by
    rw [show (u^4 * a)^3 = u^12 * a^3 by ring, show (u^6 * b)^2 = u^12 * b^2 by ring]
    ring
  rw [hden]
  exact (mul_ne_zero hu12 h)

/-- Strict j-invariant invariance: under u != 0 and non-singularity,
jInv(u^4*a, u^6*b) = jInv(a, b). -/
theorem H2_jinv (a b u : K) (hu : u ≠ 0) (h : 4 * a^3 + 27 * b^2 ≠ 0) :
    jInv (u^4 * a) (u^6 * b) = jInv a b := by
  have hu12 : u^12 ≠ 0 := pow_ne_zero 12 hu
  have hnum : 4 * ((u^4 * a)^3) = u^12 * (4 * a^3) := by
    rw [show (u^4 * a)^3 = u^12 * a^3 by ring]
    ring
  have hden : 4 * ((u^4 * a)^3) + 27 * ((u^6 * b)^2) = u^12 * (4 * a^3 + 27 * b^2) := by
    rw [show (u^4 * a)^3 = u^12 * a^3 by ring, show (u^6 * b)^2 = u^12 * b^2 by ring]
    ring
  unfold jInv
  rw [hden, hnum]
  field_simp [hu12]

/-- H2: for all a, b, u in K, if u ≠ 0 and 4*a^3 + 27*b^2 ≠ 0, then
both non-singularity preservation and strict j-invariant invariance hold. -/
theorem H2 : forall (a b u : K), u ≠ 0 -> (4 * a^3 + 27 * b^2 ≠ 0) ->
    (4 * ((u^4 * a)^3) + 27 * ((u^6 * b)^2) ≠ 0) ∧
    jInv (u^4 * a) (u^6 * b) = jInv a b := by
  intro a b u hu h
  constructor
  · exact H2_nonsing a b u hu h
  · exact H2_jinv a b u hu h

end ECDLP.R1075
