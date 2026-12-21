import Mathlib.Tactic.Ring

namespace B05A_2

/-- On a Huff curve `a*x*(y^2 - 1) = b*y*(x^2 - 1)`, the two birational V-expressions
    `y*(a*x*y + b)` and `x*(b*x*y + a)` agree identically. -/
theorem huff_linear_ratio_eq {R : Type*} [CommRing R] (a b x y : R)
    (h : a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)) :
    y * (a * x * y + b) = x * (b * x * y + a) := by
  have hd : y * (a * x * y + b) - x * (b * x * y + a) =
      a * x * (y ^ 2 - 1) - b * y * (x ^ 2 - 1) := by ring
  rw [h, sub_self] at hd
  exact sub_eq_zero.mp hd

/-- Division-free birational transfer from the Huff curve `a*x*(y^2 - 1) = b*y*(x^2 - 1)`
    onto the Weierstrass curve `V^2 = U * (U + a^2) * (U + b^2)` via
    `U = a*b*x*y`, `V = a*b*x*(b*x*y + a)`. -/
theorem huff_to_weierstrass {R : Type*} [CommRing R] (a b x y : R)
    (h : a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)) :
    let U := a * b * x * y
    let V := a * b * x * (b * x * y + a)
    V ^ 2 = U * (U + a ^ 2) * (U + b ^ 2) := by
  dsimp only
  have hlin := huff_linear_ratio_eq a b x y h
  calc
    (a * b * x * (b * x * y + a)) ^ 2
        = a ^ 2 * b ^ 2 * x * (b * x * y + a) * (x * (b * x * y + a)) := by ring
    _ = a ^ 2 * b ^ 2 * x * (b * x * y + a) * (y * (a * x * y + b)) := by rw [← hlin]
    _ = (a * b * x * y) * (a * b * x * y + a ^ 2) * (a * b * x * y + b ^ 2) := by ring

/-- Symmetric version via `V = a*b*y*(a*x*y + b)`. -/
theorem huff_to_weierstrass_symm {R : Type*} [CommRing R] (a b x y : R)
    (h : a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)) :
    let U := a * b * x * y
    let V' := a * b * y * (a * x * y + b)
    V' ^ 2 = U * (U + a ^ 2) * (U + b ^ 2) := by
  dsimp only
  have hlin := huff_linear_ratio_eq a b x y h
  have hveq : a * b * y * (a * x * y + b) = a * b * x * (b * x * y + a) := by
    calc
      a * b * y * (a * x * y + b) = a * b * (y * (a * x * y + b)) := by ring
      _ = a * b * (x * (b * x * y + a)) := by rw [hlin]
      _ = a * b * x * (b * x * y + a) := by ring
  rw [hveq]
  exact huff_to_weierstrass a b x y h

end B05A_2
