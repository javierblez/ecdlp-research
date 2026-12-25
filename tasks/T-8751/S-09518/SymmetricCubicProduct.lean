import Mathlib.Tactic

namespace SymmetricCubicProduct

theorem symmetric_cubic_product {R : Type*} [CommRing R] (x y z : R) :
    (x + y) * (y + z) * (z + x) + x * y * z =
      (x + y + z) * (x * y + y * z + z * x) := by
  ring

theorem symmetric_cubic_product_rearranged {R : Type*} [CommRing R] (x y z : R) :
    (x + y) * (y + z) * (z + x) =
      (x + y + z) * (x * y + y * z + z * x) - x * y * z := by
  ring

theorem symmetric_cubic_product_both {R : Type*} [CommRing R] (x y z : R) :
    ((x + y) * (y + z) * (z + x) + x * y * z =
      (x + y + z) * (x * y + y * z + z * x)) ∧
    ((x + y) * (y + z) * (z + x) =
      (x + y + z) * (x * y + y * z + z * x) - x * y * z) :=
  ⟨symmetric_cubic_product x y z, symmetric_cubic_product_rearranged x y z⟩

theorem symmetric_cubic_cube_sum {R : Type*} [CommRing R] (x y z : R) :
    (x + y + z) ^ 3 - (x ^ 3 + y ^ 3 + z ^ 3) =
      3 * (x + y) * (y + z) * (z + x) := by
  ring

theorem symmetric_cubic_product_perm_xy {R : Type*} [CommRing R] (x y z : R) :
    (y + x) * (x + z) * (z + y) = (x + y) * (y + z) * (z + x) := by
  ring

theorem symmetric_cubic_product_perm_yz {R : Type*} [CommRing R] (x y z : R) :
    (x + z) * (z + y) * (y + x) = (x + y) * (y + z) * (z + x) := by
  ring

theorem symmetric_cubic_product_scale {R : Type*} [CommRing R] (k x y z : R) :
    (k * x + k * y) * (k * y + k * z) * (k * z + k * x) + (k * x) * (k * y) * (k * z) =
      k ^ 3 * ((x + y + z) * (x * y + y * z + z * x)) := by
  ring

theorem symmetric_cubic_product_zero_sum {R : Type*} [CommRing R] (x y z : R)
    (h : x + y + z = 0) :
    (x + y) * (y + z) * (z + x) = -(x * y * z) := by
  rw [symmetric_cubic_product_rearranged, h]
  ring

end SymmetricCubicProduct
