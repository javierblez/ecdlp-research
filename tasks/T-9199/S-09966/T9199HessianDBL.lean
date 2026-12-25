import Mathlib.Tactic

/-!
# T-9199 (`ECDLP.R396.H1`): Hessian doubling, Joye-Quisquater unified doubling-by-permutation, and 3-torsion

Standalone zero-sorry Lean 4 + Mathlib formalization over arbitrary commutative rings `[CommRing R]`.
-/

namespace ECDLP.R396

section HessianDoubling

/-- Hessian cubic curve residual `H_d(X, Y, Z) = X^3 + Y^3 + Z^3 - 3*d*X*Y*Z`. -/
def hessResidual {R : Type*} [CommRing R] (d X Y Z : R) : R :=
  X ^ 3 + Y ^ 3 + Z ^ 3 - 3 * d * X * Y * Z

/-- Hessian projective doubling X-coordinate `X_d = Y*(Z^3 - X^3)`. -/
def hessDblX {R : Type*} [CommRing R] (X Y Z : R) : R :=
  Y * (Z ^ 3 - X ^ 3)

/-- Hessian projective doubling Y-coordinate `Y_d = X*(Y^3 - Z^3)`. -/
def hessDblY {R : Type*} [CommRing R] (X Y Z : R) : R :=
  X * (Y ^ 3 - Z ^ 3)

/-- Hessian projective doubling Z-coordinate `Z_d = Z*(X^3 - Y^3)`. -/
def hessDblZ {R : Type*} [CommRing R] (X Y Z : R) : R :=
  Z * (X ^ 3 - Y ^ 3)

/-- Joye-Quisquater projective Hessian addition X-coordinate `Y₁² X₂ Z₂ - Y₂² X₁ Z₁`. -/
def hessAddX {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  Y1 ^ 2 * X2 * Z2 - Y2 ^ 2 * X1 * Z1

/-- Joye-Quisquater projective Hessian addition Y-coordinate `X₁² Y₂ Z₂ - X₂² Y₁ Z₁`. -/
def hessAddY {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  X1 ^ 2 * Y2 * Z2 - X2 ^ 2 * Y1 * Z1

/-- Joye-Quisquater projective Hessian addition Z-coordinate `Z₁² X₂ Y₂ - Z₂² X₁ Y₁`. -/
def hessAddZ {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  Z1 ^ 2 * X2 * Y2 - Z2 ^ 2 * X1 * Y1

/-- Exact doubling residual factorization over any commutative ring `R`:
    `H_d(X_d, Y_d, Z_d) = (X^3 - Y^3)*(Y^3 - Z^3)*(Z^3 - X^3)*H_d(X, Y, Z)`. -/
theorem hess_dbl_curve_identity {R : Type*} [CommRing R] (d X Y Z : R) :
    hessResidual d (hessDblX X Y Z) (hessDblY X Y Z) (hessDblZ X Y Z) =
    (X ^ 3 - Y ^ 3) * (Y ^ 3 - Z ^ 3) * (Z ^ 3 - X ^ 3) * hessResidual d X Y Z := by
  unfold hessResidual hessDblX hessDblY hessDblZ
  ring

/-- Immediate curve preservation corollary: `H_d(X, Y, Z) = 0 → H_d(X_d, Y_d, Z_d) = 0`. -/
theorem hess_dbl_preserves_curve {R : Type*} [CommRing R] (d X Y Z : R)
    (h : hessResidual d X Y Z = 0) :
    hessResidual d (hessDblX X Y Z) (hessDblY X Y Z) (hessDblZ X Y Z) = 0 := by
  rw [hess_dbl_curve_identity, h, mul_zero]

/-- Joye-Quisquater unified doubling-by-permutation formula:
    `hessAdd (Z, X, Y) (Y, Z, X) = (-X_d, -Y_d, -Z_d)`. -/
theorem hess_jq_unified_doubling {R : Type*} [CommRing R] (X Y Z : R) :
    hessAddX Z X Y Y Z X = -hessDblX X Y Z ∧
    hessAddY Z X Y Y Z X = -hessDblY X Y Z ∧
    hessAddZ Z X Y Y Z X = -hessDblZ X Y Z := by
  unfold hessAddX hessAddY hessAddZ hessDblX hessDblY hessDblZ
  exact ⟨by ring, by ring, by ring⟩

/-- Negation equivariance under `X ↔ Y`:
    `hessDbl (Y, X, Z) = (-Y_d, -X_d, -Z_d)`, i.e. projectively `-(X_d : Y_d : Z_d)`. -/
theorem hess_dbl_neg_equivariance {R : Type*} [CommRing R] (X Y Z : R) :
    hessDblX Y X Z = -hessDblY X Y Z ∧
    hessDblY Y X Z = -hessDblX X Y Z ∧
    hessDblZ Y X Z = -hessDblZ X Y Z := by
  unfold hessDblX hessDblY hessDblZ
  exact ⟨by ring, by ring, by ring⟩

/-- Exact 3-torsion point `(1 : 0 : -1)`:
    lies on every `H_d`, doubles to `(0 : 1 : -1) = -(1 : 0 : -1)`, and
    `hessAdd (1, 0, -1) (0, 1, -1) = (1, -1, 0) = O`. -/
theorem hess_three_torsion {R : Type*} [CommRing R] (d : R) :
    hessResidual d 1 0 (-1) = 0 ∧
    hessDblX (1 : R) 0 (-1) = 0 ∧
    hessDblY (1 : R) 0 (-1) = 1 ∧
    hessDblZ (1 : R) 0 (-1) = -1 ∧
    hessAddX (1 : R) 0 (-1) 0 1 (-1) = 1 ∧
    hessAddY (1 : R) 0 (-1) 0 1 (-1) = -1 ∧
    hessAddZ (1 : R) 0 (-1) 0 1 (-1) = 0 := by
  unfold hessResidual hessDblX hessDblY hessDblZ hessAddX hessAddY hessAddZ
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/--
**`ECDLP.R396.H1`**: Bundled universal Hessian doubling, Joye-Quisquater unified
doubling-by-permutation, negation equivariance, and exact 3-torsion theorem over `[CommRing R]`.
-/
theorem H1 {R : Type*} [CommRing R] :
    (∀ d X Y Z : R,
      hessResidual d (hessDblX X Y Z) (hessDblY X Y Z) (hessDblZ X Y Z) =
      (X ^ 3 - Y ^ 3) * (Y ^ 3 - Z ^ 3) * (Z ^ 3 - X ^ 3) * hessResidual d X Y Z) ∧
    (∀ X Y Z : R,
      hessAddX Z X Y Y Z X = -hessDblX X Y Z ∧
      hessAddY Z X Y Y Z X = -hessDblY X Y Z ∧
      hessAddZ Z X Y Y Z X = -hessDblZ X Y Z) ∧
    (∀ X Y Z : R,
      hessDblX Y X Z = -hessDblY X Y Z ∧
      hessDblY Y X Z = -hessDblX X Y Z ∧
      hessDblZ Y X Z = -hessDblZ X Y Z) ∧
    (∀ d : R,
      hessResidual d 1 0 (-1) = 0 ∧
      hessDblX (1 : R) 0 (-1) = 0 ∧
      hessDblY (1 : R) 0 (-1) = 1 ∧
      hessDblZ (1 : R) 0 (-1) = -1) := by
  refine ⟨hess_dbl_curve_identity, hess_jq_unified_doubling, hess_dbl_neg_equivariance, ?_⟩
  intro d
  obtain ⟨h0, h1, h2, h3, _, _, _⟩ := hess_three_torsion d
  exact ⟨h0, h1, h2, h3⟩

end HessianDoubling

end ECDLP.R396
