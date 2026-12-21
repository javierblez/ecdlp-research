import Mathlib.Tactic.Ring

namespace B15C_1

def psi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

def psi4Fac {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 - 4 * a * b * x - 8 * b ^ 2 - a ^ 3

/-- Pure `x`-polynomial form of the general `(a, b)` 5-division polynomial `ψ_5(a, b, x)`. -/
def psi5Poly {R : Type*} [CommRing R] (a b x : R) : R :=
  32 * (x ^ 3 + a * x + b) ^ 2 * psi4Fac a b x - (psi3 a b x) ^ 3

/-- On ANY short-Weierstrass curve `y^2 = x^3 + a*x + b`, the classical division-polynomial
    recurrence `ψ_5 = ψ_4 * ψ_2^3 - ψ_3^3` (`ψ_2 = 2*y`, `ψ_4 = 4*y*psi4Fac`) eliminates `y`
    completely and equals `psi5Poly a b x`, with exact `j = 0` and `j = 1728` specializations. -/
theorem general_psi5_recurrence_and_specs {R : Type*} [CommRing R] (a b x y : R)
    (h : y ^ 2 = x ^ 3 + a * x + b) :
    ((4 * y * psi4Fac a b x) * (2 * y) ^ 3 - (psi3 a b x) ^ 3 = psi5Poly a b x) ∧
    (psi5Poly 0 b x = 5 * x ^ 12 + 380 * b * x ^ 9 - 240 * b ^ 2 * x ^ 6 - 1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4) ∧
    (psi5Poly a 0 x = 5 * x ^ 12 + 62 * a * x ^ 10 - 105 * a ^ 2 * x ^ 8 - 300 * a ^ 3 * x ^ 6 -
      125 * a ^ 4 * x ^ 4 - 50 * a ^ 5 * x ^ 2 + a ^ 6) := by
  have hy4 : y ^ 4 = (x ^ 3 + a * x + b) ^ 2 := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (x ^ 3 + a * x + b) ^ 2 := by rw [h]
  unfold psi5Poly psi4Fac psi3
  refine ⟨?_, by ring, by ring⟩
  calc (4 * y * (x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 - 4 * a * b * x - 8 * b ^ 2 - a ^ 3)) *
        (2 * y) ^ 3 - (3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2) ^ 3
      = 32 * y ^ 4 * (x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 - 4 * a * b * x - 8 * b ^ 2 - a ^ 3) -
        (3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2) ^ 3 := by ring
    _ = 32 * (x ^ 3 + a * x + b) ^ 2 *
        (x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 - 4 * a * b * x - 8 * b ^ 2 - a ^ 3) -
        (3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2) ^ 3 := by rw [hy4]

end B15C_1
