import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B29D_1

def f6J0 {R : Type*} [CommRing R] (b x : R) : R :=
  (3 * x * (x ^ 3 + 4 * b)) * (x ^ 3 - 8 * b) *
    (x ^ 9 + 228 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3)

/-- Exact `j = 0` `6`-Division Polynomial `ψ_6 / (2*y)`, Universal Recurrence Equivalence,
    `(x^3 - 8*b)` Order-6 Factorization, and CM `φ`-Equivariance Theorem over ANY `CommRing R`. -/
theorem j0_division_poly_6_factorization {R : Type*} [CommRing R] (b β c x y : R)
    (hon : y ^ 2 = x ^ 3 + b) (hβ : β ^ 3 = 1) :
    let psi2 := 2 * y
    let psi3 := 3 * x * (x ^ 3 + 4 * b)
    let psi4 := 4 * y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)
    let psi5 := 5 * x ^ 12 + 380 * b * x ^ 9 - 240 * b ^ 2 * x ^ 6 - 1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4
    (psi3 * (psi5 * psi2 ^ 2 - psi4 ^ 2) = 4 * y ^ 2 * f6J0 b x) ∧
    ((x ^ 3 - 8 * b) * (x ^ 9 + 228 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3) =
      x ^ 12 + 220 * b * x ^ 9 - 1776 * b ^ 2 * x ^ 6 - 320 * b ^ 3 * x ^ 3 - 512 * b ^ 4) ∧
    (f6J0 (c ^ 6) (2 * c ^ 2) = 0) ∧
    (f6J0 b (β * x) = β * f6J0 b x) := by
  dsimp only [f6J0]
  refine ⟨?_, by ring, by ring, ?_⟩
  · have hstep : (5 * x ^ 12 + 380 * b * x ^ 9 - 240 * b ^ 2 * x ^ 6 - 1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4) *
        (2 * y) ^ 2 - (4 * y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)) ^ 2 =
        4 * y ^ 2 * ((x ^ 3 - 8 * b) * (x ^ 9 + 228 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3)) := by ring
    rw [hstep]; ring
  · have h3 : (β * x) ^ 3 = x ^ 3 := by calc (β * x) ^ 3 = β ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [hβ]
      _ = x ^ 3 := one_mul _
    have h6 : (β * x) ^ 6 = x ^ 6 := by calc (β * x) ^ 6 = ((β * x) ^ 3) ^ 2 := by ring
      _ = (x ^ 3) ^ 2 := by rw [h3]
      _ = x ^ 6 := by ring
    have h9 : (β * x) ^ 9 = x ^ 9 := by calc (β * x) ^ 9 = ((β * x) ^ 3) ^ 3 := by ring
      _ = (x ^ 3) ^ 3 := by rw [h3]
      _ = x ^ 9 := by ring
    rw [h9, h6, h3]; ring

end B29D_1
