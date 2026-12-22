import Mathlib.Tactic

/-!
# Fabry-Perot, Free Spectral Range, Michelson, Sagnac, and Fizeau Interferometry

Five optical-resonator and precision-interferometry theorems:
1. Fabry-Perot Airy transmission bounds.
2. Free spectral range cavity-length antitonicity.
3. Michelson phase shift zero iff.
4. Sagnac phase shift odd symmetry.
5. Fizeau drag coefficient bounds.
-/

namespace FabryPerotFsrMichelsonSagnacFizeau

theorem fp_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F s : K) (hF : 0 ≤ F) : 0 < 1 / (1 + F * s ^ 2) ∧ 1 / (1 + F * s ^ 2) ≤ 1 := by
  have hd : 1 ≤ 1 + F * s ^ 2 := by linarith [mul_nonneg hF (sq_nonneg s)]
  exact ⟨div_pos one_pos (by linarith), (div_le_one (by linarith)).mpr hd⟩

theorem fsr_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c n L1 L2 : K) (hc : 0 < c) (hn : 0 < n) (hL1 : 0 < L1) (hlt : L1 < L2) :
    c / (2 * n * L2) < c / (2 * n * L1) :=
  div_lt_div_of_pos_left hc (mul_pos (by linarith) hL1) (mul_lt_mul_of_pos_left hlt (by linarith))

theorem michelson_iff {K : Type*} [Field K] [CharZero K]
    (pi d lam : K) (hp : pi ≠ 0) (hl : lam ≠ 0) : 4 * pi * d / lam = 0 ↔ d = 0 := by
  rw [div_eq_zero_iff, or_iff_left hl, mul_eq_zero,
    or_iff_right (mul_ne_zero (by norm_num : (4 : K) ≠ 0) hp)]

theorem sagnac_odd {K : Type*} [Field K] (A om c lam : K) :
    4 * A * (-om) / (c * lam) = -(4 * A * om / (c * lam)) := by
  ring

theorem fizeau_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : K) (hn : 1 ≤ n) : 0 ≤ 1 - 1 / n ^ 2 ∧ 1 - 1 / n ^ 2 < 1 := by
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  exact ⟨by linarith [(div_le_one (by linarith : (0 : K) < n ^ 2)).mpr hn2],
    by linarith [div_pos one_pos (by linarith : (0 : K) < n ^ 2)]⟩

end FabryPerotFsrMichelsonSagnacFizeau
