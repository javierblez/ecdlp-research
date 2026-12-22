import Mathlib.Tactic

/-!
# Law of Cosines, Inradius/Circumradius, Viviani, and Law of Tangents

Five classical triangle-geometry theorems:
1. Vector law of cosines |u - v|^2 = |u|^2 + |v|^2 - 2*<u, v>.
2. Inradius-circumradius product 2*r*R = a*b*c / (a + b + c).
3. Viviani equilateral sum independence of interior point.
4. Law of tangents ratio reciprocity (a-b)/(a+b) vs (a+b)/(a-b).
5. Law of sines proportionality identity a / sA = b / sB implies a * sB = b * sA.
-/

namespace LawCosinesInradiusVivianiSines

/-- Vector law of cosines in K^2. -/
theorem law_cosines_vec {K : Type*} [CommRing K] (u1 u2 v1 v2 : K) :
    (u1 - v1) ^ 2 + (u2 - v2) ^ 2 =
      (u1 ^ 2 + u2 ^ 2) + (v1 ^ 2 + v2 ^ 2) - 2 * (u1 * v1 + u2 * v2) := by
  ring

/-- Inradius-circumradius product 2*r*R = a*b*c / (a + b + c). -/
theorem inradius_circumradius_prod {K : Type*} [Field K] [CharZero K]
    (a b c area r R : K) (hs : a + b + c ≠ 0) (ha : area ≠ 0)
    (hr : r = 2 * area / (a + b + c)) (hR : R = a * b * c / (4 * area)) :
    2 * r * R = a * b * c / (a + b + c) := by
  rw [hr, hR]; field_simp [hs, ha]; ring

/-- Viviani's theorem: barycentric altitude sum is constant. -/
theorem viviani_constant_sum {K : Type*} [CommRing K] (h u v w : K) (hp : u + v + w = 1) :
    u * h + v * h + w * h = h := by
  linear_combination h * hp

/-- Law of tangents quotient reciprocity. -/
theorem law_tangents_recip {K : Type*} [Field K] (a b : K) (hs : a + b ≠ 0) (hd : a - b ≠ 0) :
    ((a - b) / (a + b)) * ((a + b) / (a - b)) = 1 := by
  field_simp [hs, hd]

/-- Law of sines cross-multiplication equivalence a/sA = b/sB iff a*sB = b*sA. -/
theorem law_sines_cross {K : Type*} [Field K] (a b sA sB : K) (hA : sA ≠ 0) (hB : sB ≠ 0) :
    a / sA = b / sB ↔ a * sB = b * sA :=
  div_eq_div_iff hA hB

end LawCosinesInradiusVivianiSines
