import Mathlib.Tactic

/-!
# Hubble Law, Redshift Scale Factor, Astroid, Lemniscate, and Catenary

Five cosmology and classical-curve-geometry theorems:
1. Hubble proportionality preserves velocity-distance ratio across galaxies.
2. Cosmological redshift scale factor a = a0/(1+z) decreases strictly with z.
3. Astroid parametric curve stays inside circle of radius a.
4. Bernoulli lemniscate reflection symmetry and origin membership.
5. Catenary rational hyperbolic identity u^2 - v^2 = 1.
-/

namespace HubbleRedshiftAstroidCardioidLemniscate

/-- Hubble law v = H0*d cancels H0 in velocity ratios. -/
theorem hubble_velocity_ratio {K : Type*} [Field K] (H0 d1 d2 : K) (hH : H0 ≠ 0) (hd2 : d2 ≠ 0) :
    (H0 * d1) / (H0 * d2) = d1 / d2 := by
  field_simp [hH, hd2]

/-- Redshift scale factor decreases strictly with z and satisfies (1+z)*a = a0. -/
theorem redshift_scale_decreasing {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a0 z1 z2 : K) (ha0 : 0 < a0) (hz1 : 0 ≤ z1) (hlt : z1 < z2) :
    a0 / (1 + z2) < a0 / (1 + z1) ∧ (1 + z1) * (a0 / (1 + z1)) = a0 := by
  have hd1 : 0 < 1 + z1 := by linarith
  exact ⟨div_lt_div_of_pos_left ha0 hd1 (by linarith), mul_div_cancel₀ a0 hd1.ne'⟩

/-- Astroid point (a*c^3, a*s^3) with c^2 + s^2 = 1 sits inside the disk of radius |a|. -/
theorem astroid_disk_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a c s : K) (hunit : c ^ 2 + s ^ 2 = 1) :
    (a * c ^ 3) ^ 2 + (a * s ^ 3) ^ 2 ≤ a ^ 2 := by
  have h1 : c ^ 6 + s ^ 6 = 1 - 3 * c ^ 2 * s ^ 2 := by
    rw [show c ^ 6 + s ^ 6 = (c ^ 2 + s ^ 2) ^ 3 - 3 * c ^ 2 * s ^ 2 * (c ^ 2 + s ^ 2) by ring, hunit]
    ring
  have h3 : (a * c ^ 3) ^ 2 + (a * s ^ 3) ^ 2 = a ^ 2 * (c ^ 6 + s ^ 6) := by ring
  rw [h3, h1]
  have h2 : 0 ≤ 3 * c ^ 2 * s ^ 2 := by positivity
  nlinarith [sq_nonneg a]

/-- Bernoulli lemniscate is symmetric under x -> -x, y -> -y and contains (0, 0). -/
theorem lemniscate_reflections {K : Type*} [CommRing K] (a x y : K)
    (h : (x ^ 2 + y ^ 2) ^ 2 = a ^ 2 * (x ^ 2 - y ^ 2)) :
    ((-x) ^ 2 + y ^ 2) ^ 2 = a ^ 2 * ((-x) ^ 2 - y ^ 2) ∧
    (x ^ 2 + (-y) ^ 2) ^ 2 = a ^ 2 * (x ^ 2 - (-y) ^ 2) ∧
    ((0 : K) ^ 2 + 0 ^ 2) ^ 2 = a ^ 2 * (0 ^ 2 - 0 ^ 2) :=
  ⟨by simpa using h, by simpa using h, by ring⟩

/-- Catenary rational hyperbolic identity ((t + t^-1)/2)^2 - ((t - t^-1)/2)^2 = 1. -/
theorem catenary_hyperbola {K : Type*} [Field K] [CharZero K] (t : K) (ht : t ≠ 0) :
    ((t + 1 / t) / 2) ^ 2 - ((t - 1 / t) / 2) ^ 2 = 1 := by
  field_simp [ht]
  ring

end HubbleRedshiftAstroidCardioidLemniscate
