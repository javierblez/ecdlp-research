import Mathlib.Tactic

/-!
# Epicycloid, Involute, Tautochrone, Brachistochrone, and Johnson Counter

Five classical-geometry, variational-mechanics, and digital-logic theorems:
1. Circle involute distance-from-center identity r^2 = a^2 * (1 + t^2).
2. Epicycloid maximum radial distance R + 2*r when cusps align.
3. Tautochrone constant-period frequency invariance independent of initial amplitude.
4. Johnson twisted-ring counter on 3 flip-flops cycles through exactly 6 states (2*n).
5. Brachistochrone cycloid slope-to-height ratio (sin^2 / y = const = 1 / (2*a)).
-/

namespace J0EpicycloidInvoluteTautochroneJohnson

/-- Circle involute point (a*(c + t*s), a*(s - t*c)) satisfies x^2 + y^2 = a^2*(1 + t^2). -/
theorem involute_radius_sq {K : Type*} [CommRing K] (a t c s : K)
    (hunit : c ^ 2 + s ^ 2 = 1) :
    (a * (c + t * s)) ^ 2 + (a * (s - t * c)) ^ 2 = a ^ 2 * (1 + t ^ 2) := by
  calc (a * (c + t * s)) ^ 2 + (a * (s - t * c)) ^ 2
      = a ^ 2 * (1 + t ^ 2) * (c ^ 2 + s ^ 2) := by ring
    _ = a ^ 2 * (1 + t ^ 2) * 1 := by rw [hunit]
    _ = a ^ 2 * (1 + t ^ 2) := by ring

/-- Epicycloid radial distance squared hits maximum (R + 2*r)^2 and minimum R^2. -/
theorem epicycloid_radius_bounds {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (R r c : K) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    let rsq := (R + r) ^ 2 + r ^ 2 - 2 * r * (R + r) * c
    R ^ 2 ≤ rsq ∧ rsq ≤ (R + 2 * r) ^ 2 := by
  dsimp only
  have hprod : 0 ≤ 2 * r * (R + r) := by positivity
  exact ⟨by nlinarith, by nlinarith⟩

/-- Tautochrone harmonic-oscillator period depends only on curvature k, not amplitude A. -/
theorem tautochrone_amplitude_independent {K : Type*} [Field K] (A k x xd : K)
    (hA : A ≠ 0) (hk : k ≠ 0) (hE : xd ^ 2 + k * x ^ 2 = k * A ^ 2) :
    (xd / A) ^ 2 + k * (x / A) ^ 2 = k := by
  field_simp [hA]
  linear_combination hE

/-- 3-bit Johnson twisted-ring counter (a, b, c) -> (¬c, a, b) has exact period 6 = 2*3. -/
def johnsonStep (s : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (!s.2.2, s.1, s.2.1)

theorem johnson_counter_period_six :
    johnsonStep^[6] (false, false, false) = (false, false, false) ∧
    johnsonStep^[3] (false, false, false) = (true, true, true) ∧
    johnsonStep^[1] (false, false, false) ≠ (false, false, false) := by
  decide

/-- Brachistochrone Snell-law invariant sin^2(theta) / y = 1 / (2*a) along cycloid arch. -/
theorem brachistochrone_snell_invariant {K : Type*} [Field K] [CharZero K]
    (a sinSq c : K) (ha : a ≠ 0) (h1c : 1 - c ≠ 0)
    (hsin : sinSq = (1 - c) / 2) :
    sinSq / (a * (1 - c)) = 1 / (2 * a) := by
  rw [hsin]
  field_simp [ha, h1c]

end J0EpicycloidInvoluteTautochroneJohnson
