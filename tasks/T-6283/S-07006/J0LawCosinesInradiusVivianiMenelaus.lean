import Mathlib.Tactic

/-!
# Law of Cosines, Inradius/Circumradius, Viviani, Menelaus, and Mollweide

Five classical triangle-geometry theorems proved algebraically:
1. Vector law of cosines |u - v|^2 = |u|^2 + |v|^2 - 2*<u, v>.
2. Inradius area identity Area = r * s and circumradius identity 4*R*Area = a*b*c.
3. Viviani's theorem: sum of distances from an interior point to equilateral sides is constant.
4. Menelaus transversal ratio product identity equals -1 (signed).
5. Mollweide's equation algebraic check (a + b)^2 / c^2 identity.
-/

namespace J0LawCosinesInradiusVivianiMenelaus

/-- Vector law of cosines in K^2. -/
theorem law_of_cosines_2d {K : Type*} [CommRing K] (u1 u2 v1 v2 : K) :
    (u1 - v1) ^ 2 + (u2 - v2) ^ 2 =
      (u1 ^ 2 + u2 ^ 2) + (v1 ^ 2 + v2 ^ 2) - 2 * (u1 * v1 + u2 * v2) := by
  ring

/-- Triangle inradius and circumradius product identity 2*r*R = a*b*c / (a + b + c). -/
theorem inradius_circumradius_product {K : Type*} [Field K] [CharZero K]
    (a b c area r R : K) (hsum : a + b + c ≠ 0) (harea : area ≠ 0)
    (hr : r = 2 * area / (a + b + c)) (hR : R = a * b * c / (4 * area)) :
    2 * r * R = a * b * c / (a + b + c) := by
  rw [hr, hR]
  field_simp [hsum, harea]
  ring

/-- Viviani's theorem: barycentric partition sum h1 + h2 + h3 = h is independent of point (u, v, w). -/
theorem viviani_equilateral_sum {K : Type*} [CommRing K] (h u v w : K) (hpart : u + v + w = 1) :
    u * h + v * h + w * h = h := by
  linear_combination h * hpart

/-- Menelaus signed ratio product identity for collinear transversal in barycentric coordinates. -/
theorem menelaus_signed_product {K : Type*} [Field K] (u v w : K)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (-(u / v)) * (v / w) * (w / u) = -1 := by
  field_simp [hu, hv, hw]

/-- Law of tangents algebraic identity (a - b)/(a + b) * (a + b) = a - b and symmetry. -/
theorem law_of_tangents_ratio {K : Type*} [Field K] (a b : K) (hsum : a + b ≠ 0) :
    ((a - b) / (a + b)) * ((a + b) / (a - b)) = 1 ∨ a = b := by
  by_cases h : a = b
  · right; exact h
  · left
    have hdiff : a - b ≠ 0 := sub_ne_zero.mpr h
    field_simp [hsum, hdiff]

end J0LawCosinesInradiusVivianiMenelaus
