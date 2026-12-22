import Mathlib.Tactic

/-!
# Fowler-Nordheim, Schottky Barrier, Shockley Diode, Ebers-Moll, and Early Effect

Five semiconductor-device and tunneling-electronics theorems:
1. Fowler-Nordheim prefactor evenness and nonnegativity.
2. Schottky barrier monotonicity.
3. Shockley diode zero current iff.
4. Ebers-Moll alpha gain bounds.
5. Early effect collector scaling bound.
-/

namespace FowlerNordheimSchottkyShockleyEbersMollEarly

theorem fn_even {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a F : K) (ha : 0 ≤ a) : 0 ≤ a * F ^ 2 ∧ a * (-F) ^ 2 = a * F ^ 2 :=
  ⟨mul_nonneg ha (sq_nonneg F), by ring⟩

theorem schottky_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p1 p2 chi : K) (hlt : p1 < p2) : p1 - chi < p2 - chi := by
  linarith

theorem shockley_iff {K : Type*} [CommRing K] [IsDomain K] (Is u : K) (hI : Is ≠ 0) :
    Is * (u - 1) = 0 ↔ u = 1 := by
  rw [mul_eq_zero, or_iff_right hI, sub_eq_zero]

theorem em_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (beta : K) (hb : 0 < beta) : 0 < beta / (beta + 1) ∧ beta / (beta + 1) < 1 :=
  ⟨div_pos hb (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem early_gt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Ic V VA : K) (hI : 0 < Ic) (hV : 0 < V) (hVA : 0 < VA) :
    Ic < Ic * (1 + V / VA) := by
  nlinarith [div_pos hV hVA]

end FowlerNordheimSchottkyShockleyEbersMollEarly
