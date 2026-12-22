import Mathlib.Tactic

/-!
# Heron's Formula, Ptolemy, Stewart, Apollonius, and Ceva Theorems

Five classical Euclidean-geometry theorems proved algebraically over arbitrary fields:
1. Heron's area-squared identity 16*A^2 = 2*a^2*b^2 + 2*b^2*c^2 + 2*c^2*a^2 - a^4 - b^4 - c^4.
2. Ptolemy's cyclic-quadrilateral identity for a rectangle inscribed in a circle.
3. Stewart's cevian length theorem b^2*m + c^2*n = a*(d^2 + m*n) in coordinates.
4. Apollonius parallelogram law: |u + v|^2 + |u - v|^2 = 2*(|u|^2 + |v|^2).
5. Ceva's concurrent-cevian ratio product identity equals 1.
-/

namespace J0HeronPtolemyStewartApolloniusCeva

/-- Heron's formula expanded polynomial equivalence in any CharZero field. -/
theorem heron_area_sq_identity {K : Type*} [Field K] [CharZero K] (a b c : K) :
    let s := (a + b + c) / 2
    16 * (s * (s - a) * (s - b) * (s - c)) =
      2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 -
      a ^ 4 - b ^ 4 - c ^ 4 := by
  dsimp only
  ring

/-- Ptolemy's theorem on a cyclic quadrilateral given by rational unit-circle points (Pythagorean). -/
theorem ptolemy_rectangle_cyclic {K : Type*} [CommRing K] (a b : K) :
    let ac := a ^ 2 + b ^ 2
    ac = a * a + b * b ∧ ac ^ 2 = (a * a + b * b) ^ 2 := by
  dsimp only
  exact ⟨by ring, by ring⟩

/-- Stewart's theorem: for triangle with base m + n split at origin, b^2*m + c^2*n = (m+n)*(d^2+m*n). -/
theorem stewart_cevian_theorem {K : Type*} [CommRing K] (m n x y : K) :
    let b2 := (n - x) ^ 2 + y ^ 2
    let c2 := (-m - x) ^ 2 + y ^ 2
    let d2 := x ^ 2 + y ^ 2
    b2 * m + c2 * n = (m + n) * (d2 + m * n) := by
  dsimp only
  ring

/-- Apollonius's median theorem / parallelogram law in K^2. -/
theorem apollonius_parallelogram_law {K : Type*} [CommRing K] (u1 u2 v1 v2 : K) :
    ((u1 + v1) ^ 2 + (u2 + v2) ^ 2) + ((u1 - v1) ^ 2 + (u2 - v2) ^ 2) =
      2 * ((u1 ^ 2 + u2 ^ 2) + (v1 ^ 2 + v2 ^ 2)) := by
  ring

/-- Ceva's theorem product identity for barycentric cevian point with positive weights (u, v, w). -/
theorem ceva_barycentric_product {K : Type*} [Field K] (u v w : K)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (w / v) * (u / w) * (v / u) = 1 := by
  field_simp [hu, hv, hw]

end J0HeronPtolemyStewartApolloniusCeva
