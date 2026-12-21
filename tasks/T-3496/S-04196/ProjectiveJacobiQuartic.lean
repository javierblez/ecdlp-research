import Mathlib.Tactic

/-!
# Billet-Joye Jacobi Quartic Unified Addition and Doubling Laws (D-03)

Original Lean 4 + Mathlib formalization of the unified addition law on Jacobi
quartic elliptic curves `E_a : y^2 = x^4 + 2*a*x^2 + 1` over any `CommRing R` /
`Field F` (side-channel-resistant unified curve model):

1. `jacobi_identity_on_curve`: `(0, 1)` lies on `y^2 = x^4 + 2*a*x^2 + 1` for every `a`.
2. `jacobi_neg_on_curve`: if `(x, y)` lies on `E_a`, then `(-x, y)` lies on `E_a`.
3. `jacobi_add_identity`: adding `(0, 1)` to any `(x, y)` returns `(x, y)` identically.
4. `jacobi_add_neg`: adding `(x, y)` and `(-x, y)` yields `(0, y^2 + 2*a*x^2 - ...)`
   with `X = 0` and `Y = (1 + x^4)*(y^2 - 2*a*x^2) - 4*x^4 = (1 - x^4)^2 = D^2`
   (projectively equal to the identity `(0, 1)`!).
5. `jacobi_add_preserves_curve`: for ANY two points `(x1, y1), (x2, y2)` on `E_a`,
   the cleared-denominator unified Billet-Joye sum `(X, Y, D)` satisfies
   `Y^2 = X^4 + 2*a*X^2*D^2 + D^4` identically over any `CommRing R`!
6. `jacobi_dbl_preserves_curve`: specializing `(x2, y2) = (x1, y1)` preserves `E_a`
   over any `CommRing R`, and over any `Field F` with `1 - x1^4 ≠ 0` the affine
   doubling point `(X/D, Y/D^2)` lands on `E_a`.
-/

namespace ProjectiveJacobiQuartic

/-- **1. Identity `(0, 1)` lies on `y^2 = x^4 + 2*a*x^2 + 1`**. -/
theorem jacobi_identity_on_curve {R : Type*} [CommRing R] (a : R) :
    (1 : R) ^ 2 = (0 : R) ^ 4 + 2 * a * (0 : R) ^ 2 + 1 := by
  ring

/-- **2. Negation `(x, y) ↦ (-x, y)` preserves `E_a`**. -/
theorem jacobi_neg_on_curve {R : Type*} [CommRing R] {a x y : R}
    (hc : y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1) :
    y ^ 2 = (-x) ^ 4 + 2 * a * (-x) ^ 2 + 1 := by
  calc y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1 := hc
    _ = (-x) ^ 4 + 2 * a * (-x) ^ 2 + 1 := by ring

/-- **3. Unified addition with identity `(0, 1)` fixes `(x, y)`**. -/
theorem jacobi_add_identity {R : Type*} [CommRing R] (a x y : R) :
    let D := 1 - x ^ 2 * (0 : R) ^ 2
    let X := x * 1 + y * 0
    let Y := (1 + x ^ 2 * 0 ^ 2) * (y * 1 + 2 * a * x * 0) + 2 * x * 0 * (x ^ 2 + 0 ^ 2)
    D = 1 ∧ X = x ∧ Y = y := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- **4. Unified addition of `P` and `-P` maps to projective identity `(0, D^2, D)`**. -/
theorem jacobi_add_neg {R : Type*} [CommRing R] {a x y : R}
    (hc : y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1) :
    let D := 1 - x ^ 2 * (-x) ^ 2
    let X := x * y + y * (-x)
    let Y := (1 + x ^ 2 * (-x) ^ 2) * (y * y + 2 * a * x * (-x)) +
      2 * x * (-x) * (x ^ 2 + (-x) ^ 2)
    X = 0 ∧ Y = D ^ 2 := by
  dsimp only
  constructor
  · ring
  · linear_combination (1 + x ^ 4) * hc

/-- **5. Cleared-denominator Billet-Joye unified addition preserves `E_a`**. -/
theorem jacobi_add_preserves_curve {R : Type*} [CommRing R]
    {a x1 y1 x2 y2 : R}
    (hc1 : y1 ^ 2 = x1 ^ 4 + 2 * a * x1 ^ 2 + 1)
    (hc2 : y2 ^ 2 = x2 ^ 4 + 2 * a * x2 ^ 2 + 1) :
    let D := 1 - x1 ^ 2 * x2 ^ 2
    let X := x1 * y2 + y1 * x2
    let Y := (1 + x1 ^ 2 * x2 ^ 2) * (y1 * y2 + 2 * a * x1 * x2) +
      2 * x1 * x2 * (x1 ^ 2 + x2 ^ 2)
    Y ^ 2 = X ^ 4 + 2 * a * X ^ 2 * D ^ 2 + D ^ 4 := by
  dsimp only
  have hYsq : ((1 + x1 ^ 2 * x2 ^ 2) * (y1 * y2 + 2 * a * x1 * x2) +
      2 * x1 * x2 * (x1 ^ 2 + x2 ^ 2)) ^ 2 =
      ((1 + x1 ^ 2 * x2 ^ 2) ^ 2 * y1 ^ 2 * y2 ^ 2 +
        (2 * x1 * x2 * (a * (1 + x1 ^ 2 * x2 ^ 2) + x1 ^ 2 + x2 ^ 2)) ^ 2) +
      4 * x1 * x2 * (1 + x1 ^ 2 * x2 ^ 2) *
        (a * (1 + x1 ^ 2 * x2 ^ 2) + x1 ^ 2 + x2 ^ 2) * (y1 * y2) := by ring
  have hX4 : (x1 * y2 + y1 * x2) ^ 4 =
      (x1 ^ 4 * y2 ^ 4 + 6 * x1 ^ 2 * x2 ^ 2 * y1 ^ 2 * y2 ^ 2 + x2 ^ 4 * y1 ^ 4) +
      4 * x1 * x2 * (x1 ^ 2 * y2 ^ 2 + x2 ^ 2 * y1 ^ 2) * (y1 * y2) := by ring
  have hX2 : (x1 * y2 + y1 * x2) ^ 2 =
      (x1 ^ 2 * y2 ^ 2 + x2 ^ 2 * y1 ^ 2) + 2 * x1 * x2 * (y1 * y2) := by ring
  have hodd : 4 * x1 * x2 * (1 + x1 ^ 2 * x2 ^ 2) *
        (a * (1 + x1 ^ 2 * x2 ^ 2) + x1 ^ 2 + x2 ^ 2) =
      4 * x1 * x2 * (x1 ^ 2 * y2 ^ 2 + x2 ^ 2 * y1 ^ 2) +
        4 * a * x1 * x2 * (1 - x1 ^ 2 * x2 ^ 2) ^ 2 := by
    linear_combination -4 * x1 * x2 ^ 3 * hc1 - 4 * x1 ^ 3 * x2 * hc2
  have heven : ((1 + x1 ^ 2 * x2 ^ 2) ^ 2 * y1 ^ 2 * y2 ^ 2 +
        (2 * x1 * x2 * (a * (1 + x1 ^ 2 * x2 ^ 2) + x1 ^ 2 + x2 ^ 2)) ^ 2) =
      (x1 ^ 4 * y2 ^ 4 + 6 * x1 ^ 2 * x2 ^ 2 * y1 ^ 2 * y2 ^ 2 + x2 ^ 4 * y1 ^ 4) +
        2 * a * (x1 ^ 2 * y2 ^ 2 + x2 ^ 2 * y1 ^ 2) * (1 - x1 ^ 2 * x2 ^ 2) ^ 2 +
        (1 - x1 ^ 2 * x2 ^ 2) ^ 4 := by
    rw [show y1 ^ 4 = (y1 ^ 2) ^ 2 by ring, show y2 ^ 4 = (y2 ^ 2) ^ 2 by ring]
    rw [hc1, hc2]; ring
  rw [hYsq, hX4, hX2]
  linear_combination heven + y1 * y2 * hodd

/-- **6. Unified Billet-Joye doubling** lands on `E_a` over any `Field F` (`1 - x^4 ≠ 0`). -/
theorem jacobi_dbl_preserves_curve {F : Type*} [Field F]
    {a x y : F} (hc : y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1) (hd : 1 - x ^ 4 ≠ 0) :
    let D := 1 - x ^ 4
    let X := 2 * x * y
    let Y := (1 + x ^ 4) * (y ^ 2 + 2 * a * x ^ 2) + 4 * x ^ 4
    (Y / D ^ 2) ^ 2 = (X / D) ^ 4 + 2 * a * (X / D) ^ 2 + 1 := by
  dsimp only
  have hcl := jacobi_add_preserves_curve hc hc
  dsimp only at hcl
  have hcl' : ((1 + x ^ 4) * (y ^ 2 + 2 * a * x ^ 2) + 4 * x ^ 4) ^ 2 =
      (2 * x * y) ^ 4 + 2 * a * (2 * x * y) ^ 2 * (1 - x ^ 4) ^ 2 + (1 - x ^ 4) ^ 4 := by
    convert hcl using 2 <;> ring
  field_simp [hd]
  linear_combination hcl'

end ProjectiveJacobiQuartic
