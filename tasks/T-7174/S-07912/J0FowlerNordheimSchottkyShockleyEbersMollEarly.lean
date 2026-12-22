import Mathlib.Tactic

/-!
# Fowler-Nordheim, Schottky Barrier, Shockley Diode, Ebers-Moll, and Early Effect

Five semiconductor-device and tunneling-electronics theorems:
1. Fowler-Nordheim field-emission prefactor a * F^2 is even and nonnegative for a >= 0.
2. Schottky barrier height phi_M - chi shifts linearly with metal work function phi_M.
3. Shockley diode current I_s * (u - 1) vanishes iff u = 1 (zero bias) for I_s != 0.
4. Ebers-Moll current gain alpha = beta / (beta + 1) lies strictly in (0, 1) for beta > 0.
5. Early effect collector scaling I_c * (1 + V / V_A) exceeds I_c when V, V_A > 0.
-/

namespace J0FowlerNordheimSchottkyShockleyEbersMollEarly

/-- Fowler-Nordheim prefactor a * F^2 is nonnegative and invariant under field reversal. -/
theorem fowler_nordheim_even {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a F : K) (ha : 0 ≤ a) :
    0 ≤ a * F ^ 2 ∧ a * (-F) ^ 2 = a * F ^ 2 :=
  ⟨mul_nonneg ha (sq_nonneg F), by ring⟩

/-- Schottky-Mott barrier phiM - chi increases strictly with work function phiM. -/
theorem schottky_barrier_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p1 p2 chi : K) (hlt : p1 < p2) :
    p1 - chi < p2 - chi := by
  linarith

/-- Shockley ideal diode current Is * (u - 1) vanishes iff u = 1 for Is != 0. -/
theorem shockley_zero_iff {K : Type*} [CommRing K] [IsDomain K] (Is u : K) (hI : Is ≠ 0) :
    Is * (u - 1) = 0 ↔ u = 1 := by
  rw [mul_eq_zero, or_iff_right hI, sub_eq_zero]

/-- Ebers-Moll forward gain alpha = beta / (beta + 1) lies strictly in (0, 1) for beta > 0. -/
theorem ebers_moll_alpha_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (beta : K) (hb : 0 < beta) :
    0 < beta / (beta + 1) ∧ beta / (beta + 1) < 1 :=
  ⟨div_pos hb (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Early effect collector modulation Ic * (1 + V / VA) exceeds Ic for Ic, V, VA > 0. -/
theorem early_effect_gt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Ic V VA : K) (hI : 0 < Ic) (hV : 0 < V) (hVA : 0 < VA) :
    Ic < Ic * (1 + V / VA) := by
  nlinarith [div_pos hV hVA]

end J0FowlerNordheimSchottkyShockleyEbersMollEarly
