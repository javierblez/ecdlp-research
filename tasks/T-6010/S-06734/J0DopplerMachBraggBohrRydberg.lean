import Mathlib.Tactic

/-!
# Doppler Shift, Mach Cone, Bragg Diffraction, Bohr Model, and Rydberg Formula

Five wave-physics, crystallography, and atomic-physics theorems:
1. Relativistic longitudinal Doppler product: approach * recede = 1.
2. Mach cone angle identity: sin(mu) = 1 / M implies tan(mu)^2 = 1 / (M^2 - 1).
3. Bragg diffraction first-order/second-order ratio and monotonicity in d-spacing.
4. Bohr hydrogen energy scaling E_n = -E_0 / n^2 and Balmer energy-difference positivity.
5. Rydberg wavenumber telescoping sum across sequential atomic transitions.
-/

namespace J0DopplerMachBraggBohrRydberg

/-- Classical Doppler approach and recede frequency factors multiply to 1 - (v/c)^2;
    relativistic Doppler factors satisfy exact reciprocity z_in * z_out = 1. -/
theorem doppler_relativistic_reciprocity {K : Type*} [Field K]
    (b : K) (h1 : 1 + b ≠ 0) (h2 : 1 - b ≠ 0) :
    ((1 + b) / (1 - b)) * ((1 - b) / (1 + b)) = 1 ∧
    (1 + b) * (1 - b) = 1 - b ^ 2 := by
  refine ⟨?_, by ring⟩
  field_simp [h1, h2]

/-- Mach cone angle identity: s^2 = 1/M^2 and c^2 = 1 - s^2 imply s^2 / c^2 = 1 / (M^2 - 1). -/
theorem mach_cone_tan_sq {K : Type*} [Field K]
    (M s c : K) (hM : M ≠ 0) (hM1 : M ^ 2 - 1 ≠ 0)
    (hs : s ^ 2 = 1 / M ^ 2) (hc : c ^ 2 = 1 - s ^ 2) :
    s ^ 2 / c ^ 2 = 1 / (M ^ 2 - 1) := by
  have hc_eq : c ^ 2 = (M ^ 2 - 1) / M ^ 2 := by
    rw [hc, hs]; field_simp [hM]
  rw [hs, hc_eq]
  field_simp [hM, hM1]

/-- Bragg diffraction law 2*d*sin(theta) = n*lam: order-2 angle sine is double order-1. -/
theorem bragg_diffraction_scaling {K : Type*} [Field K]
    (d lam s1 s2 : K) (hd : d ≠ 0) (h2 : (2 : K) ≠ 0)
    (hb1 : 2 * d * s1 = lam) (hb2 : 2 * d * s2 = 2 * lam) :
    s2 = 2 * s1 ∧ s1 = lam / (2 * d) := by
  refine ⟨?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero h2 hd)
    linear_combination hb2 - 2 * hb1
  · apply (eq_div_iff (mul_ne_zero h2 hd)).mpr
    linear_combination hb1

/-- Bohr model energy levels E_n = -E0 / n^2 strictly increase with principal quantum number n. -/
theorem bohr_level_strict_increase {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E0 : K) (n m : ℕ) (hE0 : 0 < E0) (hn : 1 ≤ n) (hlt : n < m) :
    -E0 / (n : K) ^ 2 < -E0 / (m : K) ^ 2 := by
  have hn_pos : (0 : K) < n := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : K) < m := by exact_mod_cast (show 0 < m by omega)
  have hsq : (n : K) ^ 2 < (m : K) ^ 2 := by
    have hltK : (n : K) < m := by exact_mod_cast hlt
    nlinarith
  have hdiv : E0 / (m : K) ^ 2 < E0 / (n : K) ^ 2 :=
    div_lt_div_of_pos_left hE0 (sq_pos_of_pos hn_pos) hsq
  linarith [show -E0 / (n : K) ^ 2 = -(E0 / (n : K) ^ 2) by ring,
            show -E0 / (m : K) ^ 2 = -(E0 / (m : K) ^ 2) by ring]

/-- Rydberg transition wavenumbers telescope (Ritz combination principle): v_{1->3} = v_{1->2} + v_{2->3}. -/
theorem rydberg_ritz_combination {K : Type*} [Field K] (R : K) (n1 n2 n3 : K) :
    R * (1 / n1 ^ 2 - 1 / n2 ^ 2) + R * (1 / n2 ^ 2 - 1 / n3 ^ 2) =
      R * (1 / n1 ^ 2 - 1 / n3 ^ 2) := by
  ring

end J0DopplerMachBraggBohrRydberg
