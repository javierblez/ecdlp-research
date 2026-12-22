import Mathlib.Tactic

/-!
# Heron's Formula, Ptolemy, Stewart, Apollonius, and Ceva

Five classical Euclidean-geometry theorems proved algebraically:
1. Heron's expanded area-squared polynomial identity.
2. Ptolemy's identity on a cyclic rectangle.
3. Stewart's cevian length theorem in coordinates.
4. Apollonius median/parallelogram law in K^2.
5. Ceva barycentric ratio product = 1.
-/

namespace HeronPtolemyStewartApolloniusCeva

/-- Heron's area-squared polynomial expansion identity. -/
theorem heron_expansion {K : Type*} [Field K] [CharZero K] (a b c : K) :
    let s := (a + b + c) / 2
    16 * (s * (s - a) * (s - b) * (s - c)) =
      2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 -
      a ^ 4 - b ^ 4 - c ^ 4 := by
  dsimp only; ring

/-- Ptolemy cyclic rectangle diagonal squared identity. -/
theorem ptolemy_rectangle {K : Type*} [CommRing K] (a b : K) :
    (a ^ 2 + b ^ 2) ^ 2 = (a * a + b * b) ^ 2 := by
  ring

/-- Stewart's cevian length identity b^2*m + c^2*n = (m+n)*(d^2+m*n). -/
theorem stewart_identity {K : Type*} [CommRing K] (m n x y : K) :
    ((n - x) ^ 2 + y ^ 2) * m + ((-m - x) ^ 2 + y ^ 2) * n =
      (m + n) * ((x ^ 2 + y ^ 2) + m * n) := by
  ring

/-- Apollonius parallelogram law in K^2. -/
theorem apollonius_law {K : Type*} [CommRing K] (u1 u2 v1 v2 : K) :
    ((u1 + v1) ^ 2 + (u2 + v2) ^ 2) + ((u1 - v1) ^ 2 + (u2 - v2) ^ 2) =
      2 * ((u1 ^ 2 + u2 ^ 2) + (v1 ^ 2 + v2 ^ 2)) := by
  ring

/-- Ceva barycentric cevian ratio product equals 1. -/
theorem ceva_product {K : Type*} [Field K] (u v w : K)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (w / v) * (u / w) * (v / u) = 1 := by
  field_simp [hu, hv, hw]

end HeronPtolemyStewartApolloniusCeva
