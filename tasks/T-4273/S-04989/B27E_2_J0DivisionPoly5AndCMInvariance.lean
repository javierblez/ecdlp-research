import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B27E_2

def psi5J0 {R : Type*} [CommRing R] (b x : R) : R :=
  5 * x ^ 12 + 380 * b * x ^ 9 - 240 * b ^ 2 * x ^ 6 - 1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4

/-- Exact `j = 0` `5`-Division Polynomial `ψ_5(x)`, Recurrence Equivalence, `G_6` CM-Orbit Invariance,
    and Sextic-Twist Scaling Homogeneity Theorem over ANY `CommRing R`. -/
theorem j0_division_poly_5_and_cm_invariance {R : Type*} [CommRing R] (b β u x y : R)
    (hon : y ^ 2 = x ^ 3 + b) (hβ : β ^ 3 = 1) :
    let psi2 := 2 * y
    let psi3 := 3 * x * (x ^ 3 + 4 * b)
    let psi4 := 4 * y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)
    (psi4 * psi2 ^ 3 - psi3 ^ 3 = psi5J0 b x) ∧
    (psi5J0 b (β * x) = psi5J0 b x) ∧
    (psi5J0 (b * u ^ 6) (u ^ 2 * x) = u ^ 24 * psi5J0 b x) := by
  dsimp only [psi5J0]
  refine ⟨?_, ?_, by ring⟩
  · calc 4 * y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) * (2 * y) ^ 3 - (3 * x * (x ^ 3 + 4 * b)) ^ 3
        = 32 * (y ^ 2) ^ 2 * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) - 27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3 := by ring
      _ = 32 * (x ^ 3 + b) ^ 2 * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) - 27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3 := by rw [hon]
      _ = 5 * x ^ 12 + 380 * b * x ^ 9 - 240 * b ^ 2 * x ^ 6 - 1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4 := by ring
  · have h3 : (β * x) ^ 3 = x ^ 3 := by calc (β * x) ^ 3 = β ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [hβ]
      _ = x ^ 3 := one_mul _
    calc 5 * (β * x) ^ 12 + 380 * b * (β * x) ^ 9 - 240 * b ^ 2 * (β * x) ^ 6 -
          1600 * b ^ 3 * (β * x) ^ 3 - 256 * b ^ 4
        = 5 * ((β * x) ^ 3) ^ 4 + 380 * b * ((β * x) ^ 3) ^ 3 - 240 * b ^ 2 * ((β * x) ^ 3) ^ 2 -
          1600 * b ^ 3 * (β * x) ^ 3 - 256 * b ^ 4 := by ring
      _ = 5 * (x ^ 3) ^ 4 + 380 * b * (x ^ 3) ^ 3 - 240 * b ^ 2 * (x ^ 3) ^ 2 -
          1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4 := by rw [h3]
      _ = 5 * x ^ 12 + 380 * b * x ^ 9 - 240 * b ^ 2 * x ^ 6 - 1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4 := by ring

end B27E_2
