import Mathlib

namespace R90_2_MontgomerySound

/-- Exact Montgomery REDC congruence: if `R * R_inv ≡ 1 [ZMOD p]` and `T + m * p = R * U`,
then `U ≡ T * R_inv [ZMOD p]`. -/
theorem montgomery_redc_sound (p R R_inv T m U : ℤ)
    (hinv : R * R_inv ≡ 1 [ZMOD p])
    (hdiv : T + m * p = R * U) :
    U ≡ T * R_inv [ZMOD p] := by
  rw [Int.modEq_iff_dvd] at hinv ⊢
  rcases hinv with ⟨q, hq⟩
  refine ⟨-(m * R_inv + q * U), ?_⟩
  linear_combination R_inv * hdiv - U * hq

/-- Montgomery product representation preservation: if `A ≡ a * R [ZMOD p]` and
`B ≡ b * R [ZMOD p]` and `U ≡ (A * B) * R_inv [ZMOD p]` with `R * R_inv ≡ 1 [ZMOD p]`,
then `U ≡ (a * b) * R [ZMOD p]`. -/
theorem montgomery_mul_preserves_form (p R R_inv a b A B U : ℤ)
    (hinv : R * R_inv ≡ 1 [ZMOD p])
    (hA : A ≡ a * R [ZMOD p])
    (hB : B ≡ b * R [ZMOD p])
    (hU : U ≡ A * B * R_inv [ZMOD p]) :
    U ≡ a * b * R [ZMOD p] := by
  have hAB : A * B ≡ (a * R) * (b * R) [ZMOD p] := hA.mul hB
  have h1 : A * B * R_inv ≡ (a * R) * (b * R) * R_inv [ZMOD p] := hAB.mul_right R_inv
  have h2 : (a * R) * (b * R) * R_inv = (a * b * R) * (R * R_inv) := by ring
  have h3 : (a * b * R) * (R * R_inv) ≡ (a * b * R) * 1 [ZMOD p] := hinv.mul_left (a * b * R)
  rw [mul_one] at h3
  rw [h2] at h1
  exact hU.trans (h1.trans h3)

end R90_2_MontgomerySound
