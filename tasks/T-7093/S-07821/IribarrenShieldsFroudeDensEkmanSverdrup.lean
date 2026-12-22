import Mathlib.Tactic

/-!
# Iribarren Number, Shields Parameter, Densimetric Froude, Ekman Layer, and Sverdrup

Five coastal-engineering, sediment-transport, and physical-oceanography theorems:
1. Iribarren slope monotonicity.
2. Shields sediment mobility threshold iff.
3. Densimetric Froude squared zero iff.
4. Ekman layer viscosity monotonicity.
5. Sverdrup transport inversion.
-/

namespace IribarrenShieldsFroudeDensEkmanSverdrup

theorem iribarren_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m1 m2 s : K) (hlt : m1 < m2) (hs : 0 < s) : m1 / s < m2 / s :=
  div_lt_div_of_pos_right hlt hs

theorem shields_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (tau denom tc : K) (hd : 0 < denom) : tc < tau / denom ↔ tc * denom < tau :=
  lt_div_iff₀ hd

theorem froude_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (U gp h : K) (hgp : 0 < gp) (hh : 0 < h) :
    0 ≤ U ^ 2 / (gp * h) ∧ (U ^ 2 / (gp * h) = 0 ↔ U = 0) := by
  have hd : 0 < gp * h := mul_pos hgp hh
  refine ⟨div_nonneg (sq_nonneg U) hd.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left hd.ne', sq_eq_zero_iff]

theorem ekman_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A1 A2 f H : K) (hlt : A1 < A2) (hf : 0 < f) (hH : H ≠ 0) :
    2 * A1 / (f * H ^ 2) < 2 * A2 / (f * H ^ 2) :=
  div_lt_div_of_pos_right (by linarith) (mul_pos hf (sq_pos_of_ne_zero hH))

theorem sverdrup_solve {K : Type*} [Field K] (beta V curl rho : K)
    (hb : beta ≠ 0) (hr : rho ≠ 0) (h : beta * V = curl / rho) :
    V = curl / (beta * rho) := by
  field_simp [hb, hr] at h ⊢
  linear_combination h

end IribarrenShieldsFroudeDensEkmanSverdrup
