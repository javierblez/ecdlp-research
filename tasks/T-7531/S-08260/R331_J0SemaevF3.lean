import Mathlib.Tactic

namespace ECDLP.R331

/-- First elementary symmetric polynomial in the x-coordinates. -/
def semaevE1 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R :=
  x1 + x2 + x3

/-- Second elementary symmetric polynomial in the x-coordinates. -/
def semaevE2 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R :=
  x1 * x2 + x1 * x3 + x2 * x3

/-- Third elementary symmetric polynomial in the x-coordinates. -/
def semaevE3 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R :=
  x1 * x2 * x3

/-- Semaev's third summation polynomial on a `j = 0` curve `y^2 = x^3 + b`:
`f_3(b, x_1, x_2, x_3) = e_2^2 - 4 e_1 e_3 - 4 b e_1`. -/
def semaev3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (semaevE2 x1 x2 x3) ^ 2
    - 4 * (semaevE1 x1 x2 x3) * (semaevE3 x1 x2 x3)
    - 4 * b * (semaevE1 x1 x2 x3)

/-- Elementary symmetric form of `f_3`. -/
theorem semaev3_elementary_form {R : Type*} [CommRing R]
    (b x1 x2 x3 : R) :
    semaev3 b x1 x2 x3 =
      (x1 * x2 + x1 * x3 + x2 * x3) ^ 2
        - 4 * (x1 + x2 + x3) * (x1 * x2 * x3)
        - 4 * b * (x1 + x2 + x3) := by
  rfl

/-- Complete `S_3` symmetry of `f_3` in the three x-coordinates. -/
theorem semaev3_s3_symmetry {R : Type*} [CommRing R]
    (b x1 x2 x3 : R) :
    semaev3 b x1 x2 x3 = semaev3 b x2 x1 x3 ∧
    semaev3 b x1 x2 x3 = semaev3 b x3 x2 x1 ∧
    semaev3 b x1 x2 x3 = semaev3 b x2 x3 x1 ∧
    semaev3 b x1 x2 x3 = semaev3 b x3 x1 x2 ∧
    semaev3 b x1 x2 x3 = semaev3 b x1 x3 x2 := by
  simp only [semaev3, semaevE1, semaevE2, semaevE3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- CM `ω`-equivariance modulo `p`: if `ω^2 + ω + 1 = 0` in `ZMod p`, then
`f_3(b, ωx_1, ωx_2, ωx_3) = ω f_3(b, x_1, x_2, x_3)`. -/
theorem semaev3_cm_equivariance_mod (p : ℕ) [Fact (Nat.Prime p)]
    (b x1 x2 x3 ω : ZMod p) (hω : ω ^ 2 + ω + 1 = 0) :
    semaev3 b (ω * x1) (ω * x2) (ω * x3) =
      ω * semaev3 b x1 x2 x3 := by
  have hω3 : ω ^ 3 = 1 := by
    linear_combination (ω - 1) * hω
  have hω4 : ω ^ 4 = ω := by
    calc
      ω ^ 4 = ω * ω ^ 3 := by ring
      _ = ω * 1 := by rw [hω3]
      _ = ω := by ring
  have hscale : semaev3 b (ω * x1) (ω * x2) (ω * x3) =
      ω ^ 4 * ((semaevE2 x1 x2 x3) ^ 2
        - 4 * (semaevE1 x1 x2 x3) * (semaevE3 x1 x2 x3))
        - 4 * b * ω * (semaevE1 x1 x2 x3) := by
    simp only [semaev3, semaevE1, semaevE2, semaevE3]
    ring
  rw [hscale, hω4]
  simp only [semaev3]
  ring

/-- Doubling degeneration: when `x_1 = x_2 = x`, the quadratic coefficient
vanishes and `f_3(b,x,x,z) = x^4 - 8bx - 4(x^3+b)z`. -/
theorem semaev3_doubling_degen {R : Type*} [CommRing R] (b x z : R) :
    semaev3 b x x z = x ^ 4 - 8 * b * x - 4 * (x ^ 3 + b) * z := by
  simp only [semaev3, semaevE1, semaevE2, semaevE3]
  ring

/-- Doubling root: if `4(x^3+b) ≠ 0`, then
`z = (x^4 - 8bx)/(4(x^3+b))` is a root of `f_3(b,x,x,z)`. -/
theorem semaev3_doubling_root {F : Type*} [Field F] (b x : F)
    (hden : 4 * (x ^ 3 + b) ≠ 0) :
    semaev3 b x x ((x ^ 4 - 8 * b * x) / (4 * (x ^ 3 + b))) = 0 := by
  rw [semaev3_doubling_degen]
  have h4 : (4 : F) ≠ 0 := by
    intro h
    apply hden
    rw [h, zero_mul]
  have hden' : x ^ 3 + b ≠ 0 := by
    intro h
    apply hden
    rw [h, mul_zero]
  field_simp [hden', h4]
  ring

/-- Expansion of `f_3` as a quadratic polynomial in `x_3` with coefficients
`A = (x_1 - x_2)^2`, `B = -4b - 2x_1^2 x_2 - 2x_1 x_2^2`,
`C = x_1^2 x_2^2 - 4b(x_1+x_2)`. -/
theorem semaev3_quadratic_in_x3 {R : Type*} [CommRing R]
    (b x1 x2 x3 : R) :
    semaev3 b x1 x2 x3 =
      (x1 - x2) ^ 2 * x3 ^ 2
        + (-4 * b - 2 * x1 ^ 2 * x2 - 2 * x1 * x2 ^ 2) * x3
        + (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)) := by
  simp only [semaev3, semaevE1, semaevE2, semaevE3]
  ring

/-- Exact `x_3`-discriminant identity:
`Δ_{x_3}(f_3) = 16(x_1^3 + b)(x_2^3 + b)`. -/
theorem semaev3_discriminant {R : Type*} [CommRing R] (b x1 x2 : R) :
    ((-4 * b - 2 * x1 ^ 2 * x2 - 2 * x1 * x2 ^ 2) ^ 2
        - 4 * (x1 - x2) ^ 2 * (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)))
      = 16 * (x1 ^ 3 + b) * (x2 ^ 3 + b) := by
  ring

/-- On curve points `y_i^2 = x_i^3 + b`, the `x_3`-discriminant is the
perfect square `(4 y_1 y_2)^2`. -/
theorem semaev3_discriminant_eq_square {R : Type*} [CommRing R]
    (b x1 x2 y1 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    ((-4 * b - 2 * x1 ^ 2 * x2 - 2 * x1 * x2 ^ 2) ^ 2
        - 4 * (x1 - x2) ^ 2 * (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)))
      = (4 * y1 * y2) ^ 2 := by
  rw [semaev3_discriminant, ← h1, ← h2]
  ring

/-- Packaged `j = 0` Semaev `f_3` synthesis. -/
theorem main (p : ℕ) [Fact (Nat.Prime p)] (b x1 x2 x3 ω : ZMod p)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (semaev3 b x1 x2 x3 =
      (x1 * x2 + x1 * x3 + x2 * x3) ^ 2
        - 4 * (x1 + x2 + x3) * (x1 * x2 * x3)
        - 4 * b * (x1 + x2 + x3)) ∧
    (semaev3 b x1 x2 x3 = semaev3 b x2 x3 x1) ∧
    (semaev3 b (ω * x1) (ω * x2) (ω * x3) =
      ω * semaev3 b x1 x2 x3) ∧
    (semaev3 b x1 x1 x3 = x1 ^ 4 - 8 * b * x1 - 4 * (x1 ^ 3 + b) * x3) ∧
    ((-4 * b - 2 * x1 ^ 2 * x2 - 2 * x1 * x2 ^ 2) ^ 2
        - 4 * (x1 - x2) ^ 2 * (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)))
      = 16 * (x1 ^ 3 + b) * (x2 ^ 3 + b) := by
  exact ⟨semaev3_elementary_form b x1 x2 x3,
    (semaev3_s3_symmetry (R := ZMod p) b x1 x2 x3).2.2.1,
    semaev3_cm_equivariance_mod p b x1 x2 x3 ω hω,
    semaev3_doubling_degen b x1 x3,
    semaev3_discriminant b x1 x2⟩

end ECDLP.R331
