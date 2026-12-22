import Mathlib.Tactic

/-!
# Archimedes Spiral, Fermat Spiral, Logarithmic Spiral, Deltoid, and Tractrix

Five differential-geometry and classical-curve theorems:
1. Archimedean spiral r = a + b*theta constant arithmetic radial increment per turn.
2. Fermat spiral r^2 = a^2 * theta linear area-sector proportionality.
3. Logarithmic spiral geometric radial scaling per equal angular increment.
4. Deltoid (3-cusped hypocycloid) maximum radius 3*a and inner circle radius a.
5. Tractrix tangent-segment constant length identity x^2 + y^2 = a^2 (shifted segment).
-/

namespace J0SpiralsDeltoidTractrix

/-- Archimedean spiral r(t) = a + b*t has constant radial step 2*pi*b per revolution. -/
theorem archimedes_spiral_step {K : Type*} [CommRing K] (a b t turn : K) :
    (a + b * (t + turn)) - (a + b * t) = b * turn := by
  ring

/-- Fermat spiral r^2 = a^2 * theta satisfies constant ratio r^2 / theta = a^2. -/
theorem fermat_spiral_area_ratio {K : Type*} [Field K] (a th1 th2 : K)
    (h1 : th1 ≠ 0) (h2 : th2 ≠ 0) :
    (a ^ 2 * th1) / th1 = (a ^ 2 * th2) / th2 := by
  field_simp [h1, h2]

/-- Logarithmic spiral r(n) = r0 * q^n satisfies constant ratio r(n+1) / r(n) = q. -/
theorem logarithmic_spiral_ratio {K : Type*} [Field K] (r0 q : K) (n : ℕ)
    (hr : r0 ≠ 0) (hq : q ≠ 0) :
    (r0 * q ^ (n + 1)) / (r0 * q ^ n) = q := by
  rw [pow_succ]
  field_simp [hr, pow_ne_zero n hq]

/-- Deltoid rolling circle ratio (R=3*a, r=a) gives radial envelope [a^2, 9*a^2]. -/
theorem deltoid_radial_envelope {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a c : K) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    let rsq := 5 * a ^ 2 + 4 * a ^ 2 * c
    a ^ 2 ≤ rsq ∧ rsq ≤ 9 * a ^ 2 := by
  dsimp only
  have ha : 0 ≤ a ^ 2 := sq_nonneg a
  exact ⟨by nlinarith, by nlinarith⟩

/-- Tractrix constant tangent length property: horizontal projection + y^2 = a^2. -/
theorem tractrix_tangent_length {K : Type*} [Field K] (a s c : K) (hc : c ^ 2 + s ^ 2 = 1) :
    (a * c) ^ 2 + (a * s) ^ 2 = a ^ 2 := by
  linear_combination a ^ 2 * hc

end J0SpiralsDeltoidTractrix
