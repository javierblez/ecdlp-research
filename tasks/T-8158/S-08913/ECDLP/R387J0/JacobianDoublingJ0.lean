import Mathlib.Tactic

namespace ECDLP.R387J0

/--
Main theorem `ECDLP.R387J0.H3`: Curve preservation for the $a = 0$ Jacobian doubling
formula on `j = 0` curves `E_b : Y^2 = X^3 + b * Z^6` over any `CommRing R`.
Given `A = X1^2`, `B = Y1^2`, `C = B^2`, `D = 2 * ((X1 + B)^2 - A - C)`,
`E = 3 * A`, `F = E^2`, `X3 = F - 2 * D`, `Y3 = E * (D - X3) - 8 * C`, `Z3 = 2 * Y1 * Z1`,
if `Y1^2 = X1^3 + b * Z1^6` then `Y3^2 = X3^3 + b * Z3^6` identically.
-/
theorem H3 {R : Type*} [CommRing R] (b X1 Y1 Z1 : R)
    (hE : Y1 ^ 2 = X1 ^ 3 + b * Z1 ^ 6) :
    let A := X1 ^ 2
    let B := Y1 ^ 2
    let C := B ^ 2
    let D := 2 * ((X1 + B) ^ 2 - A - C)
    let E := 3 * A
    let F := E ^ 2
    let X3 := F - 2 * D
    let Y3 := E * (D - X3) - 8 * C
    let Z3 := 2 * Y1 * Z1
    Y3 ^ 2 = X3 ^ 3 + b * Z3 ^ 6 := by
  dsimp only
  linear_combination 64 * Y1 ^ 6 * hE

/--
Equivalence of the squaring form `D = 2 * ((X1 + B)^2 - A - C)` (2M+5S) and the
direct multiplication form `D = 4 * X1 * B` (3M+4S), together with the integer
specialization of `H3`.
-/
theorem H3_int_and_3M4S_equiv (b X1 Y1 Z1 : Int)
    (hE : Y1 ^ 2 = X1 ^ 3 + b * Z1 ^ 6) :
    let A := X1 ^ 2
    let B := Y1 ^ 2
    let C := B ^ 2
    let D_sq := 2 * ((X1 + B) ^ 2 - A - C)
    let D_mul := 4 * X1 * B
    let E := 3 * A
    let F := E ^ 2
    let X3 := F - 2 * D_mul
    let Y3 := E * (D_mul - X3) - 8 * C
    let Z3 := 2 * Y1 * Z1
    D_sq = D_mul ∧ Y3 ^ 2 = X3 ^ 3 + b * Z3 ^ 6 := by
  dsimp only
  constructor
  · ring
  · linear_combination 64 * Y1 ^ 6 * hE

/--
Exact agreement with affine tangent doubling on `E_b : y^2 = x^3 + b` over any field `K`
with `2 ≠ 0`, `Y1 ≠ 0`, `Z1 ≠ 0`:
if `x = X1 / Z1^2`, `y = Y1 / Z1^3`, `λ = (3 * x^2) / (2 * y)`, `x3 = λ^2 - 2 * x`,
`y3 = λ * (x - x3) - y`, then `(X3 / Z3^2, Y3 / Z3^3) = (x3, y3)`.
-/
theorem jacobian_doubling_matches_affine {K : Type*} [Field K] (X1 Y1 Z1 : K)
    (h2 : (2 : K) ≠ 0) (hY : Y1 ≠ 0) (hZ : Z1 ≠ 0) :
    let A := X1 ^ 2
    let B := Y1 ^ 2
    let C := B ^ 2
    let D := 2 * ((X1 + B) ^ 2 - A - C)
    let E := 3 * A
    let F := E ^ 2
    let X3 := F - 2 * D
    let Y3 := E * (D - X3) - 8 * C
    let Z3 := 2 * Y1 * Z1
    let x := X1 / Z1 ^ 2
    let y := Y1 / Z1 ^ 3
    let lam := (3 * x ^ 2) / (2 * y)
    let x3 := lam ^ 2 - 2 * x
    let y3 := lam * (x - x3) - y
    X3 / Z3 ^ 2 = x3 ∧ Y3 / Z3 ^ 3 = y3 := by
  dsimp only
  constructor
  · field_simp [h2, hY, hZ]
    ring
  · field_simp [h2, hY, hZ]
    ring

/--
Projective equivalence invariance of the Jacobian doubling formula:
scaling the input Jacobian representative `(X1, Y1, Z1) ↦ (u^2 * X1, u^3 * Y1, u * Z1)`
scales the doubled output `(X3, Y3, Z3)` by `(v^2 * X3, v^3 * Y3, v * Z3)` with `v = u^4`,
preserving the exact affine point `(X3 / Z3^2, Y3 / Z3^3)`.
-/
theorem jacobian_doubling_projective_scaling {R : Type*} [CommRing R] (u X1 Y1 Z1 : R) :
    let A := X1 ^ 2
    let B := Y1 ^ 2
    let C := B ^ 2
    let D := 2 * ((X1 + B) ^ 2 - A - C)
    let E := 3 * A
    let F := E ^ 2
    let X3 := F - 2 * D
    let Y3 := E * (D - X3) - 8 * C
    let Z3 := 2 * Y1 * Z1
    let X1' := u ^ 2 * X1
    let Y1' := u ^ 3 * Y1
    let Z1' := u * Z1
    let A' := X1' ^ 2
    let B' := Y1' ^ 2
    let C' := B' ^ 2
    let D' := 2 * ((X1' + B') ^ 2 - A' - C')
    let E' := 3 * A'
    let F' := E' ^ 2
    let X3' := F' - 2 * D'
    let Y3' := E' * (D' - X3') - 8 * C'
    let Z3' := 2 * Y1' * Z1'
    X3' = (u ^ 4) ^ 2 * X3 ∧
    Y3' = (u ^ 4) ^ 3 * Y3 ∧
    Z3' = u ^ 4 * Z3 := by
  dsimp only
  refine ⟨by ring, by ring, by ring⟩

/--
Exact `j = 0` CM endomorphism equivariance in Jacobian coordinates:
when `β^3 = 1`, applying `φ(X, Y, Z) = (β * X, Y, Z)` before Jacobian doubling yields
`(β * X3, Y3, Z3)` identically without rescaling `Z`.
-/
theorem jacobian_doubling_cm_equivariant {R : Type*} [CommRing R] (β X1 Y1 Z1 : R)
    (hβ : β ^ 3 = 1) :
    let A := X1 ^ 2
    let B := Y1 ^ 2
    let C := B ^ 2
    let D := 2 * ((X1 + B) ^ 2 - A - C)
    let E := 3 * A
    let F := E ^ 2
    let X3 := F - 2 * D
    let Y3 := E * (D - X3) - 8 * C
    let Z3 := 2 * Y1 * Z1
    let X1' := β * X1
    let A' := X1' ^ 2
    let B' := Y1 ^ 2
    let C' := B' ^ 2
    let D' := 2 * ((X1' + B') ^ 2 - A' - C')
    let E' := 3 * A'
    let F' := E' ^ 2
    let X3' := F' - 2 * D'
    let Y3' := E' * (D' - X3') - 8 * C'
    let Z3' := 2 * Y1 * Z1
    X3' = β * X3 ∧ Y3' = Y3 ∧ Z3' = Z3 := by
  dsimp only
  refine ⟨?_, ?_, rfl⟩
  · linear_combination 9 * β * X1 ^ 4 * hβ
  · linear_combination -27 * (β ^ 3 + 1) * X1 ^ 6 * hβ + 36 * X1 ^ 3 * Y1 ^ 2 * hβ

end ECDLP.R387J0
