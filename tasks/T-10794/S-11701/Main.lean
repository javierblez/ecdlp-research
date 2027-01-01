import Mathlib

namespace ECDLP.R1021

/-- Numerator of the `a = 0` affine tripling map on `u = x^3`:
`N_3(u,b) = u^3 - 96 b u^2 + 48 b^2 u + 64 b^3`.

(For `E : y^2 = x^3 + b`, exact symbolic elimination of `x(3P)` from the
doubling and addition formulas yields these coefficients; see the report for
the note on the `112 b^2 u + 128 b^3` typo in the task statement.) -/
def N3 {R : Type*} [CommRing R] (u b : R) : R :=
  u ^ 3 - 96 * b * u ^ 2 + 48 * b ^ 2 * u + 64 * b ^ 3

/-- Denominator of the `a = 0` affine tripling map:
`D_3(x,b) = 9 x^2 (x^3 + 4b)^2`. -/
def D3 {R : Type*} [CommRing R] (x b : R) : R :=
  9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2

/-- Cleared-denominator affine tripling x-coordinate
`x(3P) = N_3(x^3,b) / D_3(x,b)`. -/
noncomputable def triplingX {K : Type*} [Field K] (x b : K) : K :=
  N3 (x ^ 3) b / D3 x b

/-- Induced degree-9 rational Lattès self-map on `u = x^3`
`u(3P) = N_3(u,b)^3 / (729 u^2 (u + 4b)^6)`. -/
noncomputable def triplingLattesU {K : Type*} [Field K] (u b : K) : K :=
  (N3 u b) ^ 3 / (729 * u ^ 2 * (u + 4 * b) ^ 6)

/-- `φ(x,y) = (β x, y)` with `β^3 = 1` leaves `u = x^3` invariant, so
`N_3((β x)^3, b) = N_3(x^3, b)`. -/
theorem tripling_N3_phi_invariant {R : Type*} [CommRing R]
    (β x b : R) (hβ : β ^ 3 = 1) :
    N3 ((β * x) ^ 3) b = N3 (x ^ 3) b := by
  unfold N3
  rw [mul_pow, hβ, one_mul]

/-- The tripling denominator scales as `D_3(β x, b) = β^2 D_3(x, b)`. -/
theorem tripling_D3_phi_scaling {R : Type*} [CommRing R]
    (β x b : R) (hβ : β ^ 3 = 1) :
    D3 (β * x) b = β ^ 2 * D3 x b := by
  unfold D3
  have hcube : (β * x) ^ 3 = x ^ 3 := by rw [mul_pow, hβ, one_mul]
  rw [hcube, mul_pow]
  ring

/-- The cubed tripling denominator is an exact polynomial in `u = x^3`:
`D_3(x,b)^3 = 729 (x^3)^2 (x^3 + 4b)^6`. -/
theorem tripling_D3_cube {R : Type*} [CommRing R] (x b : R) :
    (D3 x b) ^ 3 = 729 * (x ^ 3) ^ 2 * (x ^ 3 + 4 * b) ^ 6 := by
  unfold D3
  ring

/-- `φ`-equivariance of the cleared-denominator affine tripling coordinate:
under `β^3 = 1` and nonzero denominator,
`x(3 φ(P)) = β x(3P)`. -/
theorem tripling_phi_equivariance {K : Type*} [Field K]
    (β x b : K) (hβ : β ^ 3 = 1) (hden : D3 x b ≠ 0) :
    triplingX (β * x) b = β * triplingX x b := by
  unfold triplingX
  rw [tripling_N3_phi_invariant β x b hβ,
    tripling_D3_phi_scaling β x b hβ]
  have hβ2 : β ^ 2 ≠ 0 := by
    intro hz
    have h0 : β ^ 3 = 0 := by
      calc β ^ 3 = β ^ 2 * β := by ring
        _ = 0 := by rw [hz, zero_mul]
    rw [hβ] at h0
    exact one_ne_zero h0
  have hβ2ne : β ^ 2 * D3 x b ≠ 0 := mul_ne_zero hβ2 hden
  have hβinv : (β ^ 2)⁻¹ = β := by
    have hmul : β ^ 2 * β = 1 := by
      calc β ^ 2 * β = β ^ 3 := by ring
        _ = 1 := hβ
    exact inv_eq_of_mul_eq_one_right hmul
  field_simp [hden, hβ2ne]
  rw [div_eq_mul_inv, hβinv]

/-- Cubing the tripling coordinate descends to the exact degree-9 Lattès
self-map on `u = x^3`: `(x(3P))^3 = N_3(u,b)^3 / (729 u^2 (u+4b)^6)` with
`u = x^3`. -/
theorem tripling_lattes_u_cubed {K : Type*} [Field K]
    (x b : K) (_hden : D3 x b ≠ 0) :
    (triplingX x b) ^ 3 = triplingLattesU (x ^ 3) b := by
  unfold triplingX triplingLattesU
  rw [div_pow, tripling_D3_cube]

/-- Combined `ECDLP.R1021.H1` statement: `N_3` invariance, `D_3` quadratic
`φ`-scaling, affine tripling `φ`-equivariance, the exact cubed denominator
polynomial identity in `u = x^3`, and the induced degree-9 Lattès self-map. -/
theorem H1_proof {K : Type*} [Field K]
    (β x b : K) (hβ : β ^ 3 = 1) (hden : D3 x b ≠ 0) :
    N3 ((β * x) ^ 3) b = N3 (x ^ 3) b ∧
    D3 (β * x) b = β ^ 2 * D3 x b ∧
    triplingX (β * x) b = β * triplingX x b ∧
    (D3 x b) ^ 3 = 729 * (x ^ 3) ^ 2 * (x ^ 3 + 4 * b) ^ 6 ∧
    (triplingX x b) ^ 3 = triplingLattesU (x ^ 3) b := by
  exact ⟨tripling_N3_phi_invariant β x b hβ,
    tripling_D3_phi_scaling β x b hβ,
    tripling_phi_equivariance β x b hβ hden,
    tripling_D3_cube x b,
    tripling_lattes_u_cubed x b hden⟩

end ECDLP.R1021
