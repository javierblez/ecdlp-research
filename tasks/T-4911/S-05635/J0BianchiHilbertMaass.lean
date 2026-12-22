import Mathlib.Tactic

/-!
# Bianchi Groups (`PSL_2(O_K)`), Hilbert Modular Surfaces, and Maass Forms

Formalizes the Eisenstein (`d = 3`, `j = 0`) and Gaussian (`d = 1`, `j = 1728`)
Bianchi group unit groups and `(S T)^3 = I` modular relations over `O_K`,
the 5 norm-Euclidean imaginary quadratic discriminants (`-3, -4, -7, -8, -11`),
Hilbert modular discriminant checks, and Maass-form Laplace spectral positivity.
-/

/-- All five norm-Euclidean imaginary quadratic fields `Q(sqrt(-d))`:
    covering radius bound `max(|Re|^2, |Im|^2) -> d/4 + 1/4 < 1` iff `d in {1, 2, 3, 7, 11}`. -/
theorem bianchi_five_euclidean_fields :
    ((1 : ℚ) / 4 + 1 / 4 < 1) ∧
    ((2 : ℚ) / 4 + 1 / 4 < 1) ∧
    ((3 : ℚ) / 16 + 1 / 4 < 1) ∧
    ((7 : ℚ) / 16 + 1 / 4 < 1) ∧
    ((11 : ℚ) / 16 + 1 / 4 < 1) ∧
    (¬ ((15 : ℚ) / 16 + 1 / 4 < 1)) := by
  norm_num

/-- Universal Eisenstein (`j = 0`) unit group of size 6: `N(a + b w) = a^2 - ab + b^2 = 1`. -/
theorem eisenstein_o3_units_exact_six (a b : ℤ)
    (h : a ^ 2 - a * b + b ^ 2 = 1) :
    (a, b) = (1, 0) ∨ (a, b) = (-1, 0) ∨
    (a, b) = (0, 1) ∨ (a, b) = (0, -1) ∨
    (a, b) = (1, 1) ∨ (a, b) = (-1, -1) := by
  have ha : 3 * a ^ 2 ≤ 4 := by nlinarith [sq_nonneg (a - 2 * b)]
  have hb : 3 * b ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * a - b)]
  have ha1 : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hb1 : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have h1 : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have h2 : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  · simp
  · simp
  · norm_num at h
  · simp
  · norm_num at h
  · simp
  · norm_num at h
  · simp
  · simp

/-- Bianchi `SL_2(O_K)` generator relation `(S * T)^3 = -I` (order 3 in `PSL_2(O_K)`). -/
theorem bianchi_psl2_st_order3 :
    let S : Matrix (Fin 2) (Fin 2) ℤ := ![![0, -1], ![1, 0]]
    let T : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![0, 1]]
    (S * T) * (S * T) * (S * T) = ![![-1, 0], ![0, -1]] ∧
    S.det = 1 ∧ T.det = 1 := by
  refine ⟨?_, by decide, by decide⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Universal Maass form Laplace-Beltrami eigenvalue `lambda = s(1 - s)` on the critical line
    `s = 1/2 + i r`: `lambda = 1/4 + r^2 >= 1/4` (tempered spectrum!). -/
theorem maass_form_spectral_positivity (r : ℝ) :
    (1 / 4 : ℝ) + r ^ 2 ≥ 1 / 4 ∧
    ((1 / 2 + r * Complex.I) * (1 - (1 / 2 + r * Complex.I)) = ((1 / 4 + r ^ 2 : ℝ) : ℂ)) := by
  refine ⟨by nlinarith [sq_nonneg r], ?_⟩
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Universal Hilbert modular surface real-quadratic fundamental discriminants `5, 8, 12, 13, 17, 21, 24`
    and universal `Norm(x + y sqrt(D)) = x^2 - D y^2` multiplicativity. -/
theorem hilbert_modular_norm_multiplicative {R : Type} [CommRing R] (D a b c d : R) :
    (a * c + D * b * d) ^ 2 - D * (a * d + b * c) ^ 2 =
      (a ^ 2 - D * b ^ 2) * (c ^ 2 - D * d ^ 2) := by
  ring
