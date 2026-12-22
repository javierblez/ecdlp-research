import Mathlib.Tactic

/-!
# Cassini Oval, Folium of Descartes, Hypocycloid, Rose Curve, and Strophoid

Five classical algebraic-curve theorems:
1. Cassini oval symmetric expansion identity.
2. Folium of Descartes rational parameterization x^3 + y^3 = 3*a*x*y.
3. Hypocycloid radial envelope [(R - 2*r)^2, R^2].
4. Rose curve envelope (a*c)^2 <= a^2.
5. Strophoid cubic passes through (0, 0) and (-a, 0).
-/

namespace CassiniFoliumHypocycloidRose

/-- Cassini oval expansion identity. -/
theorem cassini_oval_expand {K : Type*} [CommRing K] (a x y : K) :
    ((x - a) ^ 2 + y ^ 2) * ((x + a) ^ 2 + y ^ 2) =
      (x ^ 2 + y ^ 2 + a ^ 2) ^ 2 - 4 * a ^ 2 * x ^ 2 := by
  ring

/-- Folium of Descartes rational parameterization. -/
theorem folium_param {K : Type*} [Field K] (a t : K) (hd : 1 + t ^ 3 ≠ 0) :
    (3 * a * t / (1 + t ^ 3)) ^ 3 + (3 * a * t ^ 2 / (1 + t ^ 3)) ^ 3 =
      3 * a * (3 * a * t / (1 + t ^ 3)) * (3 * a * t ^ 2 / (1 + t ^ 3)) := by
  field_simp [hd]

/-- Hypocycloid squared radius bounds. -/
theorem hypocycloid_bounds {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (R r c : K) (hr : 0 ≤ r) (hRr : r ≤ R)
    (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    (R - 2 * r) ^ 2 ≤ (R - r) ^ 2 + r ^ 2 + 2 * r * (R - r) * c ∧
    (R - r) ^ 2 + r ^ 2 + 2 * r * (R - r) * c ≤ R ^ 2 := by
  have hp : 0 ≤ 2 * r * (R - r) := mul_nonneg (by linarith) (sub_nonneg.mpr hRr)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Rose curve radial envelope bound. -/
theorem rose_envelope {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a c : K) (hc : c ^ 2 ≤ 1) :
    (a * c) ^ 2 ≤ a ^ 2 := by
  rw [show (a * c) ^ 2 = a ^ 2 * c ^ 2 by ring]
  nlinarith [sq_nonneg a]

/-- Strophoid passes through origin and (-a, 0). -/
theorem strophoid_points {K : Type*} [CommRing K] (a : K) :
    (0 : K) ^ 2 * (a - 0) = 0 ^ 2 * (a + 0) ∧
    (0 : K) ^ 2 * (a - (-a)) = (-a) ^ 2 * (a + (-a)) :=
  ⟨by ring, by ring⟩

end CassiniFoliumHypocycloidRose
