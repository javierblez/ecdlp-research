import Mathlib.Tactic.Ring

namespace B02E_2

/-- The 3-division polynomial `ψ_3(x) = 3x^4 + 6ax^2 + 12bx - a^2` of `y^2 = x^3 + a*x + b`. -/
def psi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- Cleared-denominator 3-torsion characterization: `x([2]P) = x(P)` (i.e., `(3x^2+a)^2 - 8xy^2 = 4xy^2`)
    reduces identically on the curve `y^2 = x^3 + ax + b` to `ψ_3(x) = 0`. -/
theorem doubling_x_eq_iff_psi3 {R : Type*} [CommRing R] (a b x y : R)
    (h : y ^ 2 = x ^ 3 + a * x + b) :
    (3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2 - 4 * x * y ^ 2 = -psi3 a b x := by
  unfold psi3
  calc
    (3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2 - 4 * x * y ^ 2
        = (3 * x ^ 2 + a) ^ 2 - 12 * x * y ^ 2 := by ring
    _ = (3 * x ^ 2 + a) ^ 2 - 12 * x * (x ^ 3 + a * x + b) := by rw [h]
    _ = -(3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2) := by ring

/-- Exact `j = 0` (`a = 0`) factorization `ψ_3(x) = 3 * x * (x^3 + 4b)`, identifying the
    3-torsion subgroup `{O, (0, ±√b)}` (kernel of the Vélu 3-isogeny) and the 6 non-zero x-roots. -/
theorem psi3_j0_factorization {R : Type*} [CommRing R] (b x : R) :
    psi3 0 b x = 3 * x * (x ^ 3 + 4 * b) := by
  unfold psi3
  ring

/-- Exact `j = 1728` (`b = 0`) form `ψ_3(x) = 3*(x^2 + a)^2 - 4*a^2`. -/
theorem psi3_j1728_completed_sq {R : Type*} [CommRing R] (a x : R) :
    psi3 a 0 x = 3 * (x ^ 2 + a) ^ 2 - 4 * a ^ 2 := by
  unfold psi3
  ring

end B02E_2
