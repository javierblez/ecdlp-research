import Mathlib.Tactic

/-!
# Jacobian Projective Doubling (`a = 0`) & Cost-Saving Identities on `j = 0` Curves (D-03)

Original Lean 4 + Mathlib formalization of the exact Jacobian projective
coordinate `(X : Y : Z)` (`x = X/Z^2, y = Y/Z^3`) doubling formula specialized
to `j = 0` short Weierstrass curves `Y^2 = X^3 + b * Z^6` (`a = 0`, `T-0104`):

1. `j0_jac_homog_curve`: rescaling `(X, Y, Z) ↦ (λ^2 * X, λ^3 * Y, λ * Z)`
   preserves `Y^2 = X^3 + b * Z^6` identically (weight-6 homogeneity!).
2. `j0_jac_dbl_on_curve`: the standard `a = 0` Jacobian doubling formulas
   `S = 4*X*Y^2`, `M = 3*X^2`, `X' = M^2 - 2*S`, `Y' = M*(S - X') - 8*Y^4`,
   `Z' = 2*Y*Z` strictly satisfy `(Y')^2 = (X')^3 + b * (Z')^6` over ANY `CommRing R`!
3. `j0_jac_dbl_matches_affine`: whenever `Z ≠ 0` and `2*Y ≠ 0`, `X' / (Z')^2`
   equals the affine tangent-doubling abscissa `((3*x^2)/(2*y))^2 - 2*x`!
4. `j0_jac_dbl_omega_equiv`: `φ(X, Y, Z) = (ω * X, Y, Z)` (`ω^2 + ω + 1 = 0`)
   satisfies `dbl(φ(P)) = φ(dbl(P))` identically!
5. `j0_jac_dbl_no_a_term`: specializing `M = 3*X^2 + a*Z^4` at `a = 0` eliminates
   the `a*Z^4` term completely (saving `2*S + 1*M` vs general Jacobian doubling!).
6. `j0_jac_neg_on_curve`: `(X, -Y, Z)` lies on `Y^2 = X^3 + b * Z^6`.
-/

namespace J0JacobianAddFormula

/-- `j = 0` Jacobian doubling `(X, Y, Z) ↦ (X', Y', Z')` (`1M + 5S` / `M = 3X^2`). -/
def j0JacDbl {R : Type*} [CommRing R] (X Y Z : R) : R × R × R :=
  let S := 4 * X * Y ^ 2
  let M := 3 * X ^ 2
  let X' := M ^ 2 - 2 * S
  let Y' := M * (S - X') - 8 * Y ^ 4
  let Z' := 2 * Y * Z
  (X', Y', Z')

/-- **1. Weighted projective homogeneity** of `Y^2 = X^3 + b*Z^6`. -/
theorem j0_jac_homog_curve {R : Type*} [CommRing R] {b X Y Z : R} (lam : R)
    (hc : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    (lam ^ 3 * Y) ^ 2 = (lam ^ 2 * X) ^ 3 + b * (lam * Z) ^ 6 := by
  linear_combination lam ^ 6 * hc

/-- **2. Exact curve closure of `a = 0` Jacobian doubling** over any `CommRing R`. -/
theorem j0_jac_dbl_on_curve {R : Type*} [CommRing R] {b X Y Z : R}
    (hc : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    let (X', Y', Z') := j0JacDbl X Y Z
    Y' ^ 2 = X' ^ 3 + b * Z' ^ 6 := by
  dsimp only [j0JacDbl]
  have hbZ : b * Z ^ 6 = Y ^ 2 - X ^ 3 := by linear_combination -hc
  calc (3 * X ^ 2 * (4 * X * Y ^ 2 - ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2))) - 8 * Y ^ 4) ^ 2
      = ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 + (Y ^ 2 - X ^ 3) * (2 * Y) ^ 6 := by ring
    _ = ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 + b * Z ^ 6 * (2 * Y) ^ 6 := by
        rw [← hbZ]
    _ = ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 + b * (2 * Y * Z) ^ 6 := by ring

/-- **3. Exact agreement with affine tangent doubling** over any `Field F`. -/
theorem j0_jac_dbl_matches_affine {F : Type*} [Field F] {X Y Z : F}
    (hZ : Z ≠ 0) (hY : 2 * Y ≠ 0) :
    let (X', _, Z') := j0JacDbl X Y Z
    let x := X / Z ^ 2
    let y := Y / Z ^ 3
    X' / Z' ^ 2 = ((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x := by
  dsimp only [j0JacDbl]
  have hY0 : Y ≠ 0 := by intro h0; apply hY; rw [h0]; ring
  field_simp [hZ, hY, hY0]
  ring

/-- **4. Jacobian doubling commutes with `φ(X, Y, Z) = (ω * X, Y, Z)`**. -/
theorem j0_jac_dbl_omega_equiv {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (X Y Z : R) :
    let (X', Y', Z') := j0JacDbl X Y Z
    j0JacDbl (ω * X) Y Z = (ω * X', Y', Z') := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  dsimp only [j0JacDbl]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · linear_combination (9 * X ^ 4 * ω) * hω3
  · linear_combination (-27 * X ^ 6 * (ω ^ 3 + 1) + 36 * X ^ 3 * Y ^ 2) * hω3

/-- **5. `a = 0` eliminates the `a * Z^4` term** from Jacobian tangent slope `M`. -/
theorem j0_jac_dbl_no_a_term {R : Type*} [CommRing R] (X Z : R) :
    3 * X ^ 2 + (0 : R) * Z ^ 4 = 3 * X ^ 2 := by
  ring

/-- **6. Projective negation preserves `Y^2 = X^3 + b * Z^6`**. -/
theorem j0_jac_neg_on_curve {R : Type*} [CommRing R] {b X Y Z : R}
    (hc : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    (-Y) ^ 2 = X ^ 3 + b * Z ^ 6 := by
  rwa [neg_sq]

end J0JacobianAddFormula