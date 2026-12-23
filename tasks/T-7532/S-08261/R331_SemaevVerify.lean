import Mathlib.Tactic

namespace ECDLP.R331Verify

/-- Elementary symmetric polynomials in three x-coordinates. -/
def e1 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R := x1 + x2 + x3
def e2 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R :=
  x1 * x2 + x1 * x3 + x2 * x3
def e3 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R := x1 * x2 * x3

/-- Semaev's `f_3` on `j = 0` curves `y^2 = x^3 + b`. -/
def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (e2 x1 x2 x3) ^ 2 - 4 * (e1 x1 x2 x3) * (e3 x1 x2 x3)
    - 4 * b * (e1 x1 x2 x3)

/-- Elementary form. -/
theorem semaev3_elementary_form {R : Type*} [CommRing R]
    (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 =
      (x1 * x2 + x1 * x3 + x2 * x3) ^ 2
        - 4 * (x1 + x2 + x3) * (x1 * x2 * x3)
        - 4 * b * (x1 + x2 + x3) := by
  rfl

/-- CM `ω`-equivariance modulo `p`. -/
theorem semaev3_cm_equivariance_mod (p : ℕ) [Fact (Nat.Prime p)]
    (b x1 x2 x3 ω : ZMod p) (hω : ω ^ 2 + ω + 1 = 0) :
    f3 b (ω * x1) (ω * x2) (ω * x3) = ω * f3 b x1 x2 x3 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω4 : ω ^ 4 = ω := by
    calc
      ω ^ 4 = ω * ω ^ 3 := by ring
      _ = ω * 1 := by rw [hω3]
      _ = ω := by ring
  have hscale : f3 b (ω * x1) (ω * x2) (ω * x3) =
      ω ^ 4 * ((e2 x1 x2 x3) ^ 2 - 4 * (e1 x1 x2 x3) * (e3 x1 x2 x3))
        - 4 * b * ω * (e1 x1 x2 x3) := by
    simp only [f3, e1, e2, e3]
    ring
  rw [hscale, hω4]
  simp only [f3]
  ring

/-- Doubling degeneration and root formula. -/
theorem semaev3_doubling_degen {R : Type*} [CommRing R] (b x z : R) :
    f3 b x x z = x ^ 4 - 8 * b * x - 4 * (x ^ 3 + b) * z := by
  simp only [f3, e1, e2, e3]
  ring

theorem semaev3_doubling_root {F : Type*} [Field F] (b x : F)
    (hden : 4 * (x ^ 3 + b) ≠ 0) :
    f3 b x x ((x ^ 4 - 8 * b * x) / (4 * (x ^ 3 + b))) = 0 := by
  rw [semaev3_doubling_degen]
  have h4 : (4 : F) ≠ 0 := by
    intro h; apply hden; rw [h, zero_mul]
  have hx : x ^ 3 + b ≠ 0 := by
    intro h; apply hden; rw [h, mul_zero]
  field_simp [hx, h4]
  ring

/-- Quadratic `x_3` discriminant identity `Δ = 16(x1^3+b)(x2^3+b)`. -/
theorem semaev3_discriminant {R : Type*} [CommRing R] (b x1 x2 : R) :
    ((-4 * b - 2 * x1 ^ 2 * x2 - 2 * x1 * x2 ^ 2) ^ 2
        - 4 * (x1 - x2) ^ 2 * (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)))
      = 16 * (x1 ^ 3 + b) * (x2 ^ 3 + b) := by
  ring

/-- Curve-point discriminant square form `Δ = (4 y1 y2)^2`. -/
theorem semaev3_discriminant_eq_square {R : Type*} [CommRing R]
    (b x1 x2 y1 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    ((-4 * b - 2 * x1 ^ 2 * x2 - 2 * x1 * x2 ^ 2) ^ 2
        - 4 * (x1 - x2) ^ 2 * (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)))
      = (4 * y1 * y2) ^ 2 := by
  rw [semaev3_discriminant, ← h1, ← h2]
  ring

/-- Packaged verifier support. -/
theorem main (p : ℕ) [Fact (Nat.Prime p)] (b x1 x2 x3 ω : ZMod p)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (f3 b x1 x2 x3 =
      (x1 * x2 + x1 * x3 + x2 * x3) ^ 2
        - 4 * (x1 + x2 + x3) * (x1 * x2 * x3)
        - 4 * b * (x1 + x2 + x3)) ∧
    (f3 b (ω * x1) (ω * x2) (ω * x3) = ω * f3 b x1 x2 x3) ∧
    (f3 b x1 x1 x3 = x1 ^ 4 - 8 * b * x1 - 4 * (x1 ^ 3 + b) * x3) ∧
    ((-4 * b - 2 * x1 ^ 2 * x2 - 2 * x1 * x2 ^ 2) ^ 2
        - 4 * (x1 - x2) ^ 2 * (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)))
      = 16 * (x1 ^ 3 + b) * (x2 ^ 3 + b) := by
  exact ⟨semaev3_elementary_form b x1 x2 x3,
    semaev3_cm_equivariance_mod p b x1 x2 x3 ω hω,
    semaev3_doubling_degen b x1 x3,
    semaev3_discriminant b x1 x2⟩

end ECDLP.R331Verify
