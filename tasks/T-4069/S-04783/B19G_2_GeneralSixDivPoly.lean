import Mathlib.Tactic.Ring

namespace B19G_2

def psi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

def psi4Fac {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 - 4 * a * b * x - 8 * b ^ 2 - a ^ 3

def psi5Poly {R : Type*} [CommRing R] (a b x : R) : R :=
  32 * (x ^ 3 + a * x + b) ^ 2 * psi4Fac a b x - (psi3 a b x) ^ 3

/-- Pure `x`-polynomial cofactor `ψ_6(a, b, x, y) / (2*y) = ψ_3 * (ψ_5 - 4 * psi4Fac^2)`. -/
def psi6Fac {R : Type*} [CommRing R] (a b x : R) : R :=
  psi3 a b x * (psi5Poly a b x - 4 * (psi4Fac a b x) ^ 2)

/-- Classical general `(a, b)` 6-division polynomial recurrence and `j = 0` specialization over ANY
    `CommRing R`:
    1. `ψ_2 * (2*y * psi6Fac) = ψ_3 * (ψ_5 * ψ_2^2 - ψ_4^2)` identically (`ψ_2 = 2*y`, `ψ_4 = 4*y*psi4Fac`),
       certifying that `ψ_6` is divisible by `2*y` and `ψ_3` (matching `E[2] ⊆ E[6]` and `E[3] ⊆ E[6]`!).
    2. Exact `j = 0` (`a = 0`) closed form of the `2*y*ψ_3`-reduced 6-torsion polynomial
       `ψ_5(0, b, x) - 4*psi4Fac(0, b, x)^2 = x^12 + 220*b*x^9 - 1776*b^2*x^6 - 320*b^3*x^3 - 512*b^4`! -/
theorem general_psi6_recurrence_and_j0_spec {R : Type*} [CommRing R] (a b x y : R) :
    let psi2 := 2 * y
    let psi4 := 4 * y * psi4Fac a b x
    let psi6 := 2 * y * psi6Fac a b x
    (psi2 * psi6 = psi3 a b x * (psi5Poly a b x * psi2 ^ 2 - psi4 ^ 2)) ∧
    (psi5Poly 0 b x - 4 * (psi4Fac 0 b x) ^ 2 =
      x ^ 12 + 220 * b * x ^ 9 - 1776 * b ^ 2 * x ^ 6 - 320 * b ^ 3 * x ^ 3 - 512 * b ^ 4) := by
  unfold psi6Fac psi5Poly psi4Fac psi3
  dsimp only
  exact ⟨by ring, by ring⟩

end B19G_2
