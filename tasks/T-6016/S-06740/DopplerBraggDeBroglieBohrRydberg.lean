import Mathlib.Tactic

/-!
# Bragg Diffraction, de Broglie, Photoelectric, Bohr Model, and Rydberg

Five wave-physics, crystallography, and atomic-physics theorems:
1. Bragg order scaling 2*d*sin(theta_n) = n*lambda implies sin(theta_2) = 2*sin(theta_1).
2. de Broglie reciprocity lambda * p = h and momentum-doubling halving identity.
3. Photoelectric stopping potential threshold and energy linearity e*V = h*f - phi.
4. Bohr energy levels E_n = -E0 / n^2 strictly increase with n.
5. Rydberg-Ritz combination telescoping across three principal quantum numbers.
-/

namespace DopplerBraggDeBroglieBohrRydberg

/-- Bragg diffraction law: second-order sine is twice first-order sine at fixed d and lambda. -/
theorem bragg_order_ratio {K : Type*} [Field K] [CharZero K]
    (d lam s1 s2 : K) (hd : d ≠ 0)
    (h1 : 2 * d * s1 = lam) (h2 : 2 * d * s2 = 2 * lam) :
    s2 = 2 * s1 ∧ s1 = lam / (2 * d) := by
  refine ⟨?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hd)
    linear_combination h2 - 2 * h1
  · apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hd)).mpr
    linear_combination h1

/-- de Broglie wavelength reciprocity and momentum-doubling halving. -/
theorem de_broglie_wavelength_law {K : Type*} [Field K] [CharZero K]
    (h p : K) (hp : p ≠ 0) :
    (h / p) * p = h ∧ h / (2 * p) = (h / p) / 2 := by
  exact ⟨div_mul_cancel₀ h hp, by field_simp [hp]⟩

/-- Photoelectric stopping potential vanishes at threshold and scales linearly above it. -/
theorem photoelectric_threshold_law {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (h f f0 e : K) (he : 0 < e) (hfreq : f0 ≤ f) (hh : 0 ≤ h) :
    let V (x : K) := (h * x - h * f0) / e
    V f0 = 0 ∧ 0 ≤ V f ∧ e * V f = h * (f - f0) := by
  dsimp only
  refine ⟨by simp, div_nonneg (by nlinarith) he.le, ?_⟩
  rw [mul_div_cancel₀ _ he.ne']; ring

/-- Bohr hydrogen energy levels E_n = -E0 / n^2 strictly increase for 1 <= n < m. -/
theorem bohr_energy_monotonic {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E0 : K) (n m : ℕ) (hE0 : 0 < E0) (hn : 1 ≤ n) (hlt : n < m) :
    -E0 / (n : K) ^ 2 < -E0 / (m : K) ^ 2 := by
  have hn_pos : (0 : K) < n := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : K) < m := by exact_mod_cast (show 0 < m by omega)
  have hltK : (n : K) < m := by exact_mod_cast hlt
  have hsq : (n : K) ^ 2 < (m : K) ^ 2 := by nlinarith
  have hdiv : E0 / (m : K) ^ 2 < E0 / (n : K) ^ 2 :=
    div_lt_div_of_pos_left hE0 (sq_pos_of_pos hn_pos) hsq
  linarith [show -E0 / (n : K) ^ 2 = -(E0 / (n : K) ^ 2) by ring,
            show -E0 / (m : K) ^ 2 = -(E0 / (m : K) ^ 2) by ring]

/-- Rydberg-Ritz combination principle telescopes across energy levels n1, n2, n3. -/
theorem rydberg_telescoping {K : Type*} [Field K] (R n1 n2 n3 : K) :
    R * (1 / n1 ^ 2 - 1 / n2 ^ 2) + R * (1 / n2 ^ 2 - 1 / n3 ^ 2) =
      R * (1 / n1 ^ 2 - 1 / n3 ^ 2) := by
  ring

end DopplerBraggDeBroglieBohrRydberg
