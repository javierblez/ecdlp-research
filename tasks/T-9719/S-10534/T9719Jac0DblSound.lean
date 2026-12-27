import Mathlib.Tactic

/-!
# T-9719 (Wave R982 Step 1): Pure Polynomial Soundness of `a = 0` Jacobian Doubling

In `namespace R982`, we define `OnJac0`, `jacDblX`, `jacDblY`, `jacDblZ`, and `H1`
matching the R982 reduction on `T-0104`, and prove `theorem h1_proof {K : Type*} [Field K] : R982.H1 K`
via the universal purely constructive `CommRing` polynomial identity
`(jacDblY X Y)^2 - ((jacDblX X Y)^3 + b * (jacDblZ Y Z)^6) = 64 * Y^6 * (Y^2 - (X^3 + b * Z^6))`
with zero nonzero side conditions and valid in every characteristic.
-/

namespace R982

/-- Jacobian projective curve predicate for `a = 0` (`j = 0`): `Y^2 = X^3 + b * Z^6`. -/
def OnJac0 {R : Type*} [CommRing R] (b X Y Z : R) : Prop :=
  Y ^ 2 = X ^ 3 + b * Z ^ 6

/-- 3M+4S `a = 0` Jacobian doubling `X`-coordinate: `X_2 = 9*X^4 - 8*X*Y^2`. -/
def jacDblX {R : Type*} [CommRing R] (X Y : R) : R :=
  9 * X ^ 4 - 8 * X * Y ^ 2

/-- 3M+4S `a = 0` Jacobian doubling `Y`-coordinate: `Y_2 = 3*X^2*(4*X*Y^2 - X_2) - 8*Y^4`. -/
def jacDblY {R : Type*} [CommRing R] (X Y : R) : R :=
  3 * X ^ 2 * (4 * X * Y ^ 2 - jacDblX X Y) - 8 * Y ^ 4

/-- 3M+4S `a = 0` Jacobian doubling `Z`-coordinate: `Z_2 = 2*Y*Z`. -/
def jacDblZ {R : Type*} [CommRing R] (Y Z : R) : R :=
  2 * Y * Z

/-- Target contract `R982.H1`: unconditional Jacobian doubling soundness over any `[Field K]`. -/
def H1 (K : Type*) [Field K] : Prop :=
  ∀ (b X Y Z : K), OnJac0 b X Y Z → OnJac0 b (jacDblX X Y) (jacDblY X Y) (jacDblZ Y Z)

/-- Universal polynomial cofactor identity over any commutative ring `R`. -/
theorem jacDbl_cofactor {R : Type*} [CommRing R] (b X Y Z : R) :
    (jacDblY X Y) ^ 2 - ((jacDblX X Y) ^ 3 + b * (jacDblZ Y Z) ^ 6) =
      64 * Y ^ 6 * (Y ^ 2 - (X ^ 3 + b * Z ^ 6)) := by
  unfold jacDblY jacDblX jacDblZ
  ring

/-- Purely constructive `CommRing` Jacobian doubling soundness (no side conditions). -/
theorem jacDbl_sound_ring {R : Type*} [CommRing R] (b X Y Z : R)
    (h : OnJac0 b X Y Z) : OnJac0 b (jacDblX X Y) (jacDblY X Y) (jacDblZ Y Z) := by
  unfold OnJac0 jacDblY jacDblX jacDblZ at *
  linear_combination 64 * Y ^ 6 * h

/-- Exact R982 Step 1 target theorem over any `[Field K]` (purely constructive). -/
theorem h1_proof {K : Type*} [Field K] : R982.H1 K := by
  intro b X Y Z h
  exact jacDbl_sound_ring b X Y Z h

/-- Weighted Jacobian projective scaling invariance of `OnJac0`. -/
theorem onJac0_scale {R : Type*} [CommRing R] {b X Y Z u : R}
    (h : OnJac0 b X Y Z) : OnJac0 b (u ^ 2 * X) (u ^ 3 * Y) (u * Z) := by
  unfold OnJac0 at *
  linear_combination u ^ 6 * h

/-- Weighted scaling equivariance of `(jacDblX, jacDblY, jacDblZ)` with weight `u^4`. -/
theorem jacDbl_scale_equiv {R : Type*} [CommRing R] (X Y Z u : R) :
    jacDblX (u ^ 2 * X) (u ^ 3 * Y) = (u ^ 4) ^ 2 * jacDblX X Y ∧
    jacDblY (u ^ 2 * X) (u ^ 3 * Y) = (u ^ 4) ^ 3 * jacDblY X Y ∧
    jacDblZ (u ^ 3 * Y) (u * Z) = (u ^ 4) * jacDblZ Y Z := by
  unfold jacDblY jacDblX jacDblZ
  refine ⟨by ring, by ring, by ring⟩

/-- Negation equivariance: `(X, -Y, Z)` doubles to `(X_2, Y_2, -Z_2)`, equivalent to `(X_2, -Y_2, Z_2)`. -/
theorem jacDbl_neg_equiv {R : Type*} [CommRing R] (X Y Z : R) :
    jacDblX X (-Y) = jacDblX X Y ∧
    jacDblY X (-Y) = jacDblY X Y ∧
    jacDblZ (-Y) Z = -jacDblZ Y Z := by
  unfold jacDblY jacDblX jacDblZ
  refine ⟨by ring, by ring, by ring⟩

/-- Exact coordinatewise CM `φ`-equivariance for `β^2 + β + 1 = 0`. -/
theorem jacDbl_phi_equiv {R : Type*} [CommRing R] {β : R} (hβ : β ^ 2 + β + 1 = 0)
    (X Y Z : R) :
    jacDblX (β * X) Y = β * jacDblX X Y ∧
    jacDblY (β * X) Y = jacDblY X Y ∧
    jacDblZ Y Z = jacDblZ Y Z := by
  have hβ3 : β ^ 3 = 1 := by linear_combination (β - 1) * hβ
  unfold jacDblY jacDblX jacDblZ
  refine ⟨?_, ?_, rfl⟩
  · linear_combination 9 * X ^ 4 * β * hβ3
  · linear_combination -27 * X ^ 6 * (β ^ 3 + 1) * hβ3 + 36 * X ^ 3 * Y ^ 2 * hβ3

/-- Exact affine projection compatibility: `(X_2 / Z_2^2, Y_2 / Z_2^3)` matches affine doubling of `(X/Z^2, Y/Z^3)`. -/
theorem jacDbl_affine_compat {K : Type*} [Field K] (X Y Z : K)
    (hZ : Z ≠ 0) (h2Y : 2 * Y ≠ 0) :
    let x := X / Z ^ 2
    let y := Y / Z ^ 3
    let lam := 3 * x ^ 2 / (2 * y)
    let x2 := lam ^ 2 - 2 * x
    let y2 := lam * (x - x2) - y
    jacDblX X Y / (jacDblZ Y Z) ^ 2 = x2 ∧
    jacDblY X Y / (jacDblZ Y Z) ^ 3 = y2 := by
  have h2 : (2 : K) ≠ 0 := left_ne_zero_of_mul h2Y
  have hY : Y ≠ 0 := right_ne_zero_of_mul h2Y
  dsimp only
  unfold jacDblY jacDblX jacDblZ
  constructor
  · field_simp [hZ, h2, hY]
    ring
  · field_simp [hZ, h2, hY]
    ring

end R982
