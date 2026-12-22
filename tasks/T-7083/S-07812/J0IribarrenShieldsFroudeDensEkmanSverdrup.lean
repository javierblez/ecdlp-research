import Mathlib.Tactic

/-!
# Iribarren Number, Shields Parameter, Densimetric Froude, Ekman Layer, and Sverdrup

Five coastal-engineering, sediment-transport, and physical-oceanography theorems:
1. Iribarren surf similarity slope / s grows strictly with beach slope.
2. Shields incipient-motion condition tau / drho_g_d > theta_c iff tau > theta_c * drho_g_d.
3. Densimetric Froude squared U^2 / (g' * h) is nonnegative and zero iff U = 0.
4. Ekman layer thickness ratio dE / H strictly positive for positive Coriolis-viscosity depth.
5. Sverdrup transport beta * V = curl / rho solves linearly for meridional transport V.
-/

namespace J0IribarrenShieldsFroudeDensEkmanSverdrup

/-- Iribarren number m / s grows strictly with beach slope m for steepness factor s > 0. -/
theorem iribarren_slope_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m1 m2 s : K) (hlt : m1 < m2) (hs : 0 < s) :
    m1 / s < m2 / s :=
  div_lt_div_of_pos_right hlt hs

/-- Shields sediment mobility exceeds critical threshold iff shear stress exceeds critical stress. -/
theorem shields_motion_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (tau denom tc : K) (hd : 0 < denom) :
    tc < tau / denom ↔ tc * denom < tau :=
  lt_div_iff₀ hd

/-- Densimetric Froude squared U^2 / (gp * h) >= 0 vanishes iff velocity U = 0. -/
theorem froude_dens_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (U gp h : K) (hgp : 0 < gp) (hh : 0 < h) :
    0 ≤ U ^ 2 / (gp * h) ∧ (U ^ 2 / (gp * h) = 0 ↔ U = 0) := by
  have hd : 0 < gp * h := mul_pos hgp hh
  refine ⟨div_nonneg (sq_nonneg U) hd.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left hd.ne', sq_eq_zero_iff]

/-- Ekman depth ratio 2 * Az / (f * H^2) grows strictly with eddy viscosity Az. -/
theorem ekman_layer_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A1 A2 f H : K) (hlt : A1 < A2) (hf : 0 < f) (hH : H ≠ 0) :
    2 * A1 / (f * H ^ 2) < 2 * A2 / (f * H ^ 2) :=
  div_lt_div_of_pos_right (by linarith) (mul_pos hf (sq_pos_of_ne_zero hH))

/-- Sverdrup ocean balance: beta * V = curl / rho gives V = curl / (beta * rho). -/
theorem sverdrup_transport_solve {K : Type*} [Field K] (beta V curl rho : K)
    (hb : beta ≠ 0) (hr : rho ≠ 0) (h : beta * V = curl / rho) :
    V = curl / (beta * rho) := by
  field_simp [hb, hr] at h ⊢
  linear_combination h

end J0IribarrenShieldsFroudeDensEkmanSverdrup
