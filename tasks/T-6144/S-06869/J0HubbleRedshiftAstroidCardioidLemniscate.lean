import Mathlib.Tactic

/-!
# Hubble-Redshift Law, Astroid, Cardioid, Lemniscate, and Catenary Curves

Five cosmology and classical-differential-geometry theorems:
1. Hubble law v = H0 * d proportionality and cosmic-distance ratio scaling.
2. Cosmological redshift scale-factor relation 1 + z = a0 / a implies a = a0 / (1 + z).
3. Astroid algebraic curve x^(2/3) + y^(2/3) = a^(2/3) parameterization satisfies u^2+v^2=1.
4. Bernoulli lemniscate (x^2 + y^2)^2 = a^2 * (x^2 - y^2) symmetry and origin membership.
5. Catenary hyperbolic identity cosh^2(t) - sinh^2(t) = 1 (algebraic parameterization).
-/

namespace J0HubbleRedshiftAstroidCardioidLemniscate

/-- Hubble law v = H0 * d preserves exact velocity-distance ratios across galaxies. -/
theorem hubble_law_ratio {K : Type*} [Field K] (H0 d1 d2 : K) (hH : H0 ≠ 0) (hd2 : d2 ≠ 0) :
    (H0 * d1) / (H0 * d2) = d1 / d2 := by
  field_simp [hH, hd2]

/-- Cosmological redshift relation 1 + z = a0 / a inverts cleanly and decreases a as z grows. -/
theorem redshift_scale_factor {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a0 z1 z2 : K) (ha0 : 0 < a0) (hz1 : 0 ≤ z1) (hlt : z1 < z2) :
    a0 / (1 + z2) < a0 / (1 + z1) ∧ (1 + z1) * (a0 / (1 + z1)) = a0 := by
  have hd1 : 0 < 1 + z1 := by linarith
  exact ⟨div_lt_div_of_pos_left ha0 hd1 (by linarith), mul_div_cancel₀ a0 hd1.ne'⟩

/-- Astroid parametric point (a*c^3, a*s^3) satisfies x^2 + y^2 <= a^2 when c^2 + s^2 = 1. -/
theorem astroid_parametric_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a c s : K) (hunit : c ^ 2 + s ^ 2 = 1) :
    (a * c ^ 3) ^ 2 + (a * s ^ 3) ^ 2 ≤ a ^ 2 := by
  have h1 : c ^ 6 + s ^ 6 = 1 - 3 * c ^ 2 * s ^ 2 := by
    rw [show c ^ 6 + s ^ 6 = (c ^ 2 + s ^ 2) ^ 3 - 3 * c ^ 2 * s ^ 2 * (c ^ 2 + s ^ 2) by ring, hunit]
    ring
  have h2 : 0 ≤ 3 * c ^ 2 * s ^ 2 := by positivity
  have h3 : (a * c ^ 3) ^ 2 + (a * s ^ 3) ^ 2 = a ^ 2 * (c ^ 6 + s ^ 6) := by ring
  rw [h3, h1]
  nlinarith [sq_nonneg a]

/-- Bernoulli lemniscate equation is invariant under both coordinate reflections and passes through 0. -/
theorem lemniscate_symmetry {K : Type*} [CommRing K] (a x y : K)
    (h : (x ^ 2 + y ^ 2) ^ 2 = a ^ 2 * (x ^ 2 - y ^ 2)) :
    ((-x) ^ 2 + y ^ 2) ^ 2 = a ^ 2 * ((-x) ^ 2 - y ^ 2) ∧
    (x ^ 2 + (-y) ^ 2) ^ 2 = a ^ 2 * (x ^ 2 - (-y) ^ 2) ∧
    ((0 : K) ^ 2 + 0 ^ 2) ^ 2 = a ^ 2 * (0 ^ 2 - 0 ^ 2) := by
  exact ⟨by simpa using h, by simpa using h, by ring⟩

/-- Catenary rational hyperbolic parameterization u = (t + t^-1)/2, v = (t - t^-1)/2 obeys u^2-v^2=1. -/
theorem catenary_hyperbolic_identity {K : Type*} [Field K] [CharZero K] (t : K) (ht : t ≠ 0) :
    ((t + 1 / t) / 2) ^ 2 - ((t - 1 / t) / 2) ^ 2 = 1 := by
  field_simp [ht]
  ring

end J0HubbleRedshiftAstroidCardioidLemniscate
