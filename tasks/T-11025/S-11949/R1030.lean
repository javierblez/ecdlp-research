import Mathlib

namespace ECDLP.R1030

/-- The degree-15 truncated formal-group series `w_3(z, b) = z^3 + b z^9 + 3 b^2 z^15`
on the `j = 0` curve `y^2 = x^3 + b`, in formal-group coordinates `z = -x/y`, `w = -1/y`. -/
def w3 {R : Type*} [CommRing R] (z b : R) : R :=
  z ^ 3 + b * z ^ 9 + 3 * b ^ 2 * z ^ 15

/-- From `β^2 + β + 1 = 0` in any commutative ring we get `β^3 = 1`. -/
theorem beta_cube_eq_one {R : Type*} [CommRing R] (β : R)
    (h : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  have hfac : β ^ 3 - 1 = (β - 1) * (β ^ 2 + β + 1) := by ring
  rw [h, mul_zero] at hfac
  exact sub_eq_zero.mp hfac

/-- From `p ∣ β^2 + β + 1` over the integers we get `p ∣ β^3 - 1`. -/
theorem dvd_beta_cube_sub_one (p β : ℤ) (h : p ∣ β ^ 2 + β + 1) :
    p ∣ β ^ 3 - 1 := by
  rcases h with ⟨k, hk⟩
  refine ⟨k * (β - 1), ?_⟩
  calc
    β ^ 3 - 1 = (β - 1) * (β ^ 2 + β + 1) := by ring
    _ = (β - 1) * (p * k) := by rw [hk]
    _ = p * (k * (β - 1)) := by ring

/-- Negation oddness: `w_3(-z, b) = -w_3(z, b)`. -/
theorem w3_neg {R : Type*} [CommRing R] (z b : R) :
    w3 (-z) b = -w3 z b := by
  unfold w3
  ring

/-- Formal-group `φ`-invariance over any commutative ring with `β^2 + β + 1 = 0`. -/
theorem w3_phi {R : Type*} [CommRing R] (β z b : R)
    (h : β ^ 2 + β + 1 = 0) : w3 (β * z) b = w3 z b := by
  have h3 : β ^ 3 = 1 := beta_cube_eq_one β h
  have h9 : β ^ 9 = 1 := by
    calc
      β ^ 9 = (β ^ 3) ^ 3 := by ring
      _ = 1 := by rw [h3]; norm_num
  have h15 : β ^ 15 = 1 := by
    calc
      β ^ 15 = (β ^ 3) ^ 5 := by ring
      _ = 1 := by rw [h3]; norm_num
  unfold w3
  rw [mul_pow, mul_pow, mul_pow, h3, h9, h15]
  ring

/-- Divisibility form over `ℤ`: `p ∣ β^2 + β + 1` implies
`p ∣ (w_3(β z, b) - w_3(z, b))`. -/
theorem dvd_w3_phi_sub (p β z b : ℤ) (h : p ∣ β ^ 2 + β + 1) :
    p ∣ w3 (β * z) b - w3 z b := by
  have h3 : p ∣ β ^ 3 - 1 := dvd_beta_cube_sub_one p β h
  have h9 : p ∣ β ^ 9 - 1 := by
    rcases h3 with ⟨k, hk⟩
    refine ⟨k * (β ^ 6 + β ^ 3 + 1), ?_⟩
    calc
      β ^ 9 - 1 = (β ^ 3 - 1) * (β ^ 6 + β ^ 3 + 1) := by ring
      _ = (p * k) * (β ^ 6 + β ^ 3 + 1) := by rw [hk]
      _ = p * (k * (β ^ 6 + β ^ 3 + 1)) := by ring
  have h15 : p ∣ β ^ 15 - 1 := by
    rcases h3 with ⟨k, hk⟩
    refine ⟨k * (β ^ 12 + β ^ 9 + β ^ 6 + β ^ 3 + 1), ?_⟩
    calc
      β ^ 15 - 1 =
          (β ^ 3 - 1) * (β ^ 12 + β ^ 9 + β ^ 6 + β ^ 3 + 1) := by ring
      _ = (p * k) * (β ^ 12 + β ^ 9 + β ^ 6 + β ^ 3 + 1) := by rw [hk]
      _ = p * (k * (β ^ 12 + β ^ 9 + β ^ 6 + β ^ 3 + 1)) := by ring
  rcases h3 with ⟨a, ha⟩
  rcases h9 with ⟨a9, ha9⟩
  rcases h15 with ⟨a15, ha15⟩
  have hw : w3 (β * z) b - w3 z b =
      (β ^ 3 - 1) * z ^ 3 + b * (β ^ 9 - 1) * z ^ 9 +
        3 * b ^ 2 * (β ^ 15 - 1) * z ^ 15 := by
    unfold w3
    ring
  refine ⟨a * z ^ 3 + b * a9 * z ^ 9 + 3 * b ^ 2 * a15 * z ^ 15, ?_⟩
  rw [hw, ha, ha9, ha15]
  ring

/-- Exact residual vanishing through degree 20:
`z^3 + b w_3^3 - w_3 = b^3 z^21 (12 + 19 b z^6 + 36 b^2 z^12 + 27 b^3 z^18 + 27 b^4 z^24)`. -/
theorem residual {R : Type*} [CommRing R] (z b : R) :
    z ^ 3 + b * (w3 z b) ^ 3 - w3 z b =
      b ^ 3 * z ^ 21 *
        (12 + 19 * b * z ^ 6 + 36 * b ^ 2 * z ^ 12 +
          27 * b ^ 3 * z ^ 18 + 27 * b ^ 4 * z ^ 24) := by
  unfold w3
  ring

/-- Bundled statement `ECDLP.R1030.H1`. -/
theorem H1 (p β : ℤ) (hβ : p ∣ β ^ 2 + β + 1) (z b : ℤ) :
    p ∣ (w3 (β * z) b - w3 z b) ∧
    w3 (-z) b = -w3 z b ∧
    z ^ 3 + b * (w3 z b) ^ 3 - w3 z b =
      b ^ 3 * z ^ 21 *
        (12 + 19 * b * z ^ 6 + 36 * b ^ 2 * z ^ 12 +
          27 * b ^ 3 * z ^ 18 + 27 * b ^ 4 * z ^ 24) :=
  ⟨dvd_w3_phi_sub p β z b hβ, w3_neg z b, residual z b⟩

/-- Main theorem alias. -/
theorem main (p β : ℤ) (hβ : p ∣ β ^ 2 + β + 1) (z b : ℤ) :
    p ∣ (w3 (β * z) b - w3 z b) ∧
    w3 (-z) b = -w3 z b ∧
    z ^ 3 + b * (w3 z b) ^ 3 - w3 z b =
      b ^ 3 * z ^ 21 *
        (12 + 19 * b * z ^ 6 + 36 * b ^ 2 * z ^ 12 +
          27 * b ^ 3 * z ^ 18 + 27 * b ^ 4 * z ^ 24) :=
  H1 p β hβ z b

end ECDLP.R1030
