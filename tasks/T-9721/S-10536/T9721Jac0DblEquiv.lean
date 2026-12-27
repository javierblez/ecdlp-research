import Mathlib.Tactic

/-!
# T-9721 (Wave R982 Step 3): Exact Coordinatewise CM-Equivariance and Negation-Skew-Symmetry
# of `a = 0` Jacobian Doubling

In `namespace R982`, we define `jacDblX`, `jacDblY`, `jacDblZ`, and `H3` matching the R982
reduction on `T-0104`, and prove `theorem h3_proof {K : Type*} [Field K] : R982.H3 K`
(purely constructive `[propext, Quot.sound]`, valid in every characteristic), together with
`φ^2`-equivariance, full `τ(X, Y, Z) = (β * X, -Y, Z)` equivariance, and affine projection
negation consistency `(X_2 / (-Z_2)^2, Y_2 / (-Z_2)^3) = (X_2 / Z_2^2, -(Y_2 / Z_2^3))`.
-/

namespace R982

/-- 3M+4S `a = 0` Jacobian doubling `X`-coordinate: `X_2 = 9*X^4 - 8*X*Y^2`. -/
def jacDblX {R : Type*} [CommRing R] (X Y : R) : R :=
  9 * X ^ 4 - 8 * X * Y ^ 2

/-- 3M+4S `a = 0` Jacobian doubling `Y`-coordinate: `Y_2 = 3*X^2*(4*X*Y^2 - X_2) - 8*Y^4`. -/
def jacDblY {R : Type*} [CommRing R] (X Y : R) : R :=
  3 * X ^ 2 * (4 * X * Y ^ 2 - jacDblX X Y) - 8 * Y ^ 4

/-- 3M+4S `a = 0` Jacobian doubling `Z`-coordinate: `Z_2 = 2*Y*Z`. -/
def jacDblZ {R : Type*} [CommRing R] (Y Z : R) : R :=
  2 * Y * Z

/-- Target contract `R982.H3`: all five coordinatewise CM and negation equivariance laws. -/
def H3 (K : Type*) [Field K] : Prop :=
  ∀ (β X Y Z : K), β ^ 2 + β + 1 = 0 →
    jacDblX (β * X) Y = β * jacDblX X Y ∧
    jacDblY (β * X) Y = jacDblY X Y ∧
    jacDblX X (-Y) = jacDblX X Y ∧
    jacDblY X (-Y) = jacDblY X Y ∧
    jacDblZ (-Y) Z = -(jacDblZ Y Z)

theorem beta_cube_eq_one {R : Type*} [CommRing R] {β : R}
    (hβ : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  linear_combination (β - 1) * hβ

/-- Conjunct 1: `jacDblX (β * X) Y = β * jacDblX X Y`. -/
theorem jacDblX_phi {R : Type*} [CommRing R] {β : R}
    (hβ : β ^ 2 + β + 1 = 0) (X Y : R) :
    jacDblX (β * X) Y = β * jacDblX X Y := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one hβ
  unfold jacDblX
  linear_combination 9 * X ^ 4 * β * hβ3

/-- Conjunct 2: `jacDblY (β * X) Y = jacDblY X Y`. -/
theorem jacDblY_phi {R : Type*} [CommRing R] {β : R}
    (hβ : β ^ 2 + β + 1 = 0) (X Y : R) :
    jacDblY (β * X) Y = jacDblY X Y := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one hβ
  unfold jacDblY jacDblX
  linear_combination -27 * X ^ 6 * (β ^ 3 + 1) * hβ3 + 36 * X ^ 3 * Y ^ 2 * hβ3

/-- Conjunct 3: `jacDblX X (-Y) = jacDblX X Y`. -/
theorem jacDblX_neg {R : Type*} [CommRing R] (X Y : R) :
    jacDblX X (-Y) = jacDblX X Y := by
  unfold jacDblX
  ring

/-- Conjunct 4: `jacDblY X (-Y) = jacDblY X Y`. -/
theorem jacDblY_neg {R : Type*} [CommRing R] (X Y : R) :
    jacDblY X (-Y) = jacDblY X Y := by
  unfold jacDblY jacDblX
  ring

/-- Conjunct 5: `jacDblZ (-Y) Z = -(jacDblZ Y Z)`. -/
theorem jacDblZ_neg {R : Type*} [CommRing R] (Y Z : R) :
    jacDblZ (-Y) Z = -(jacDblZ Y Z) := by
  unfold jacDblZ
  ring

/-- Purely constructive `CommRing` version of all five conjuncts of `R982.H3`. -/
theorem h3_ring {R : Type*} [CommRing R] (β X Y Z : R) (hβ : β ^ 2 + β + 1 = 0) :
    jacDblX (β * X) Y = β * jacDblX X Y ∧
    jacDblY (β * X) Y = jacDblY X Y ∧
    jacDblX X (-Y) = jacDblX X Y ∧
    jacDblY X (-Y) = jacDblY X Y ∧
    jacDblZ (-Y) Z = -(jacDblZ Y Z) :=
  ⟨jacDblX_phi hβ X Y, jacDblY_phi hβ X Y, jacDblX_neg X Y, jacDblY_neg X Y, jacDblZ_neg Y Z⟩

/-- Exact R982 Step 3 target theorem over any `[Field K]` (purely constructive). -/
theorem h3_proof {K : Type*} [Field K] : R982.H3 K := by
  intro β X Y Z hβ
  exact h3_ring β X Y Z hβ

/-- Combined `τ(X, Y, Z) = (β * X, -Y, Z)` equivariance under `a = 0` Jacobian doubling. -/
theorem jacDbl_tau_equiv {R : Type*} [CommRing R] {β : R}
    (hβ : β ^ 2 + β + 1 = 0) (X Y Z : R) :
    jacDblX (β * X) (-Y) = β * jacDblX X Y ∧
    jacDblY (β * X) (-Y) = jacDblY X Y ∧
    jacDblZ (-Y) Z = -(jacDblZ Y Z) := by
  refine ⟨?_, ?_, jacDblZ_neg Y Z⟩
  · rw [jacDblX_neg, jacDblX_phi hβ]
  · rw [jacDblY_neg, jacDblY_phi hβ]

/-- `φ^2(X, Y, Z) = (β^2 * X, Y, Z)` equivariance under `a = 0` Jacobian doubling. -/
theorem jacDbl_phi2_equiv {R : Type*} [CommRing R] {β : R}
    (hβ : β ^ 2 + β + 1 = 0) (X Y : R) :
    jacDblX (β ^ 2 * X) Y = β ^ 2 * jacDblX X Y ∧
    jacDblY (β ^ 2 * X) Y = jacDblY X Y := by
  have hmul : β ^ 2 * X = β * (β * X) := by ring
  rw [hmul, jacDblX_phi hβ, jacDblX_phi hβ, jacDblY_phi hβ, jacDblY_phi hβ]
  exact ⟨by ring, rfl⟩

/-- Affine projection of `(X_2, Y_2, -Z_2)` equals the negation `-(X_2 / Z_2^2, Y_2 / Z_2^3)`. -/
theorem jacDbl_neg_affine_proj {K : Type*} [Field K] (X Y Z : K) :
    jacDblX X (-Y) / (jacDblZ (-Y) Z) ^ 2 = jacDblX X Y / (jacDblZ Y Z) ^ 2 ∧
    jacDblY X (-Y) / (jacDblZ (-Y) Z) ^ 3 = -(jacDblY X Y / (jacDblZ Y Z) ^ 3) := by
  rw [jacDblX_neg, jacDblY_neg, jacDblZ_neg]
  constructor
  · have hsq : (-(jacDblZ Y Z)) ^ 2 = (jacDblZ Y Z) ^ 2 := by ring
    rw [hsq]
  · have hcu : (-(jacDblZ Y Z)) ^ 3 = -((jacDblZ Y Z) ^ 3) := by ring
    rw [hcu, div_neg]

end R982
