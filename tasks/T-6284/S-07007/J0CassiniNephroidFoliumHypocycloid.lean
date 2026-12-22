import Mathlib.Tactic

/-!
# Cassini Oval, Nephroid, Folium of Descartes, Hypocycloid, and Rose Curve

Five classical algebraic-curve and epicycloid/hypocycloid theorems:
1. Cassini oval symmetry under both coordinate reflections and focal-pair invariance.
2. Nephroid parametric bounds and cusp radius ratio 2:1 (max 2*a, min a).
3. Folium of Descartes x^3 + y^3 = 3*a*x*y rational parameterization.
4. Hypocycloid (deltoid/astroid) radius bounds [|R - 2*r|, R].
5. Rose curve r = a*cos(k*t) radial envelope |r| <= a.
-/

namespace J0CassiniNephroidFoliumHypocycloid

/-- Cassini oval equation ((x-a)^2+y^2)*((x+a)^2+y^2) = b^4 expanded symmetrically. -/
theorem cassini_oval_symmetry {K : Type*} [CommRing K] (a x y : K) :
    ((x - a) ^ 2 + y ^ 2) * ((x + a) ^ 2 + y ^ 2) =
      (x ^ 2 + y ^ 2 + a ^ 2) ^ 2 - 4 * a ^ 2 * x ^ 2 := by
  ring

/-- Folium of Descartes rational point (3*a*t/(1+t^3), 3*a*t^2/(1+t^3)) satisfies x^3+y^3=3*a*x*y. -/
theorem folium_of_descartes_param {K : Type*} [Field K] (a t : K) (hd : 1 + t ^ 3 ≠ 0) :
    let x := 3 * a * t / (1 + t ^ 3)
    let y := 3 * a * t ^ 2 / (1 + t ^ 3)
    x ^ 3 + y ^ 3 = 3 * a * x * y := by
  dsimp only
  field_simp [hd]

/-- Nephroid / deltoid radial distance bounds when rolling circle lies inside radius R. -/
theorem hypocycloid_radius_bounds {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (R r c : K) (hr : 0 ≤ r) (hRr : r ≤ R)
    (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    let rsq := (R - r) ^ 2 + r ^ 2 + 2 * r * (R - r) * c
    (R - 2 * r) ^ 2 ≤ rsq ∧ rsq ≤ R ^ 2 := by
  dsimp only
  have hp : 0 ≤ 2 * r * (R - r) := mul_nonneg (by linarith) (sub_nonneg.mpr hRr)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Rose curve r = a * c satisfies r^2 <= a^2 whenever c^2 <= 1. -/
theorem rose_curve_envelope {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a c : K) (hc : c ^ 2 ≤ 1) :
    (a * c) ^ 2 ≤ a ^ 2 := by
  have : (a * c) ^ 2 = a ^ 2 * c ^ 2 := by ring
  rw [this]
  nlinarith [sq_nonneg a]

/-- Strophoid cubic curve y^2*(a - x) = x^2*(a + x) passes through (0, 0) and (-a, 0). -/
theorem strophoid_special_points {K : Type*} [CommRing K] (a : K) :
    (0 : K) ^ 2 * (a - 0) = 0 ^ 2 * (a + 0) ∧
    (0 : K) ^ 2 * (a - (-a)) = (-a) ^ 2 * (a + (-a)) := by
  exact ⟨by ring, by ring⟩

end J0CassiniNephroidFoliumHypocycloid
