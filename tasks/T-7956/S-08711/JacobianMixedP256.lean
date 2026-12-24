import Mathlib

/-!
# T-7956: Formalization of 3M+5S a=-3 Jacobian Doubling, 12M+4S General Addition, and 8M+3S Mixed Addition

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only) covering:
1. `jacDblNeg3` (EFD `dbl-2001-b`, exact `3M + 5S` for `a = -3`): curve preservation over
   `[CommRing R]` and exact affine tangent-doubling equivalence over `[Field F]`.
2. `jacAdd` (EFD `add-1998-cmo-2`, exact `12M + 4S`): curve preservation over `[CommRing R]`
   and exact affine chord-addition equivalence over `[Field F]`.
3. `jacMadd` (EFD `madd-2004-hmv`, exact `8M + 3S` with `Z2 = 1`): exact equality with
   `jacAdd` at `Z2 = 1`, curve preservation over `[CommRing R]`, scale equivariance
   `(λ^2 X1, λ^3 Y1, λ Z1) + (x2, y2) ↦ (λ^6 X3, λ^9 Y3, λ^3 Z3)`, and exact affine
   chord-addition equivalence over `[Field F]`.
-/

namespace JacobianMixedP256

section RingFormulas

variable {R : Type*} [CommRing R]

/-- Jacobian Weierstrass curve equation `Y^2 = X^3 + a X Z^4 + b Z^6`. -/
def onJac (a b X Y Z : R) : Prop :=
  Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6

/-- Exact `3M + 5S` Jacobian doubling for `a = -3` (EFD `dbl-2001-b`). -/
def jacDblNeg3 (X Y Z : R) : R × R × R :=
  let delta := Z ^ 2
  let gamma := Y ^ 2
  let beta := X * gamma
  let alpha := 3 * (X - delta) * (X + delta)
  let X3 := alpha ^ 2 - 8 * beta
  let Z3 := (Y + Z) ^ 2 - gamma - delta
  let Y3 := alpha * (4 * beta - X3) - 8 * gamma ^ 2
  (X3, Y3, Z3)

/-- Exact `12M + 4S` general Jacobian addition (EFD `add-1998-cmo-2`). -/
def jacAdd (X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let Z1Z1 := Z1 ^ 2
  let Z2Z2 := Z2 ^ 2
  let U1 := X1 * Z2Z2
  let U2 := X2 * Z1Z1
  let S1 := Y1 * Z2 * Z2Z2
  let S2 := Y2 * Z1 * Z1Z1
  let H := U2 - U1
  let HH := H ^ 2
  let HHH := H * HH
  let r := S2 - S1
  let V := U1 * HH
  let X3 := r ^ 2 - HHH - 2 * V
  let Y3 := r * (V - X3) - S1 * HHH
  let Z3 := Z1 * Z2 * H
  (X3, Y3, Z3)

/-- Exact `8M + 3S` mixed Jacobian-affine addition (`Z2 = 1`, EFD `madd-2004-hmv`). -/
def jacMadd (X1 Y1 Z1 x2 y2 : R) : R × R × R :=
  let Z1Z1 := Z1 ^ 2
  let U2 := x2 * Z1Z1
  let S2 := y2 * Z1 * Z1Z1
  let H := U2 - X1
  let HH := H ^ 2
  let HHH := H * HH
  let r := S2 - Y1
  let V := X1 * HH
  let X3 := r ^ 2 - HHH - 2 * V
  let Y3 := r * (V - X3) - Y1 * HHH
  let Z3 := Z1 * H
  (X3, Y3, Z3)

/-- **`3M + 5S` `a = -3` doubling preserves the Jacobian curve equation**. -/
theorem jac_dbl_neg3_on_curve (b X Y Z : R) (h : onJac (-3) b X Y Z) :
    onJac (-3) b (jacDblNeg3 X Y Z).1 (jacDblNeg3 X Y Z).2.1 (jacDblNeg3 X Y Z).2.2 := by
  dsimp only [onJac, jacDblNeg3] at h ⊢
  linear_combination 64 * Y ^ 6 * h

/-- **Exact `8M + 3S` mixed addition equals `12M + 4S` general addition with `Z2 = 1`**. -/
theorem jac_madd_eq_add_one (X1 Y1 Z1 x2 y2 : R) :
    jacMadd X1 Y1 Z1 x2 y2 = jacAdd X1 Y1 Z1 x2 y2 1 := by
  dsimp only [jacMadd, jacAdd]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- **`12M + 4S` general Jacobian addition preserves the Jacobian curve equation**
for arbitrary `a, b` over any commutative ring. -/
theorem jac_add_12m4s_on_curve (a b X1 Y1 Z1 X2 Y2 Z2 : R)
    (h1 : onJac a b X1 Y1 Z1) (h2 : onJac a b X2 Y2 Z2) :
    onJac a b (jacAdd X1 Y1 Z1 X2 Y2 Z2).1
      (jacAdd X1 Y1 Z1 X2 Y2 Z2).2.1
      (jacAdd X1 Y1 Z1 X2 Y2 Z2).2.2 := by
  dsimp only [onJac, jacAdd] at h1 h2 ⊢
  set Z1Z1 := Z1 ^ 2
  set Z2Z2 := Z2 ^ 2
  set U1 := X1 * Z2Z2
  set U2 := X2 * Z1Z1
  set S1 := Y1 * Z2 * Z2Z2
  set S2 := Y2 * Z1 * Z1Z1
  set H := U2 - U1
  have h1' : S1 ^ 2 = U1 ^ 3 + a * U1 * (Z1 * Z2) ^ 4 + b * (Z1 * Z2) ^ 6 := by
    linear_combination Z2 ^ 6 * h1
  have h2' : S2 ^ 2 = U2 ^ 3 + a * U2 * (Z1 * Z2) ^ 4 + b * (Z1 * Z2) ^ 6 := by
    linear_combination Z1 ^ 6 * h2
  linear_combination
    (H ^ 3 * (2 * H ^ 3 + 3 * U1 * H ^ 2 - (S2 - S1) ^ 2)) * h1' +
    (H ^ 3 * ((S2 - S1) ^ 2 - H ^ 3 - 3 * U1 * H ^ 2)) * h2'

/-- **`8M + 3S` mixed Jacobian-affine addition preserves the Jacobian curve equation**. -/
theorem jac_madd_8m3s_on_curve (a b X1 Y1 Z1 x2 y2 : R)
    (h1 : onJac a b X1 Y1 Z1) (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    onJac a b (jacMadd X1 Y1 Z1 x2 y2).1
      (jacMadd X1 Y1 Z1 x2 y2).2.1
      (jacMadd X1 Y1 Z1 x2 y2).2.2 := by
  rw [jac_madd_eq_add_one]
  apply jac_add_12m4s_on_curve a b X1 Y1 Z1 x2 y2 1 h1
  dsimp only [onJac]
  simpa using h2

/-- **Scale equivariance of `8M + 3S` mixed addition**: scaling the Jacobian point
`(X1, Y1, Z1) ↦ (λ^2 X1, λ^3 Y1, λ Z1)` while keeping `(x2, y2)` affine scales the output
by `(λ^6 X3, λ^9 Y3, λ^3 Z3)`. -/
theorem jac_madd_scale_equivariant (lam X1 Y1 Z1 x2 y2 : R) :
    let M := jacMadd X1 Y1 Z1 x2 y2
    let Ms := jacMadd (lam ^ 2 * X1) (lam ^ 3 * Y1) (lam * Z1) x2 y2
    Ms.1 = lam ^ 6 * M.1 ∧ Ms.2.1 = lam ^ 9 * M.2.1 ∧ Ms.2.2 = lam ^ 3 * M.2.2 := by
  dsimp only [jacMadd]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end RingFormulas

section AffineEquivalence

variable {F : Type*} [Field F]

/-- **Affine equivalence of `3M + 5S` `a = -3` Jacobian doubling**: recovering
`(X3/Z3^2, Y3/Z3^3)` reproduces the exact affine tangent-doubling formula on `y^2 = x^3 - 3x + b`. -/
theorem jac_dbl_neg3_matches_affine (X Y Z : F) (hZ : Z ≠ 0) (hY : Y ≠ 0) (h2 : (2 : F) ≠ 0) :
    let x := X / Z ^ 2
    let y := Y / Z ^ 3
    let lam := (3 * x ^ 2 - 3) / (2 * y)
    let x3 := lam ^ 2 - 2 * x
    let y3 := lam * (x - x3) - y
    let D := jacDblNeg3 X Y Z
    D.1 / D.2.2 ^ 2 = x3 ∧ D.2.1 / D.2.2 ^ 3 = y3 := by
  dsimp only [jacDblNeg3]
  have hZ3 : (Y + Z) ^ 2 - Y ^ 2 - Z ^ 2 = 2 * Y * Z := by ring
  rw [hZ3]
  have h2YZ : 2 * Y * Z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hY) hZ
  have h2y : 2 * (Y / Z ^ 3) ≠ 0 := by
    apply mul_ne_zero h2
    exact div_ne_zero hY (pow_ne_zero 3 hZ)
  constructor
  · field_simp [hZ, hY, h2, h2YZ, h2y]
    ring
  · field_simp [hZ, hY, h2, h2YZ, h2y]
    ring

/-- **Affine equivalence of `12M + 4S` general Jacobian addition**: for distinct affine
x-coordinates `X1/Z1^2 ≠ X2/Z2^2`, `(X3/Z3^2, Y3/Z3^3)` reproduces exact affine chord addition. -/
theorem jac_add_12m4s_matches_affine (X1 Y1 Z1 X2 Y2 Z2 : F)
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hx : X1 / Z1 ^ 2 ≠ X2 / Z2 ^ 2) :
    let x1 := X1 / Z1 ^ 2
    let y1 := Y1 / Z1 ^ 3
    let x2 := X2 / Z2 ^ 2
    let y2 := Y2 / Z2 ^ 3
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    let A := jacAdd X1 Y1 Z1 X2 Y2 Z2
    A.1 / A.2.2 ^ 2 = x3 ∧ A.2.1 / A.2.2 ^ 3 = y3 := by
  dsimp only [jacAdd]
  have hdx : X2 / Z2 ^ 2 - X1 / Z1 ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hH : X2 * Z1 ^ 2 - X1 * Z2 ^ 2 ≠ 0 := by
    intro h0
    apply hdx
    field_simp [hZ1, hZ2]
    linear_combination h0
  have hlam : (Y2 / Z2 ^ 3 - Y1 / Z1 ^ 3) / (X2 / Z2 ^ 2 - X1 / Z1 ^ 2) =
      (Y2 * Z1 ^ 3 - Y1 * Z2 ^ 3) / (Z1 * Z2 * (X2 * Z1 ^ 2 - X1 * Z2 ^ 2)) := by
    field_simp [hZ1, hZ2, hdx, hH]
  rw [hlam]
  generalize hHdef : X2 * Z1 ^ 2 - X1 * Z2 ^ 2 = H at hH ⊢
  constructor
  · field_simp [hZ1, hZ2, hH]
    rw [← hHdef]
    ring
  · field_simp [hZ1, hZ2, hH]
    rw [← hHdef]
    ring

/-- **Affine equivalence of `8M + 3S` mixed Jacobian-affine addition**: for `X1/Z1^2 ≠ x2`,
`(X3/Z3^2, Y3/Z3^3)` reproduces exact affine chord addition with `(x2, y2)`. -/
theorem jac_madd_8m3s_matches_affine (X1 Y1 Z1 x2 y2 : F)
    (hZ1 : Z1 ≠ 0) (hx : X1 / Z1 ^ 2 ≠ x2) :
    let x1 := X1 / Z1 ^ 2
    let y1 := Y1 / Z1 ^ 3
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    let M := jacMadd X1 Y1 Z1 x2 y2
    M.1 / M.2.2 ^ 2 = x3 ∧ M.2.1 / M.2.2 ^ 3 = y3 := by
  have h := jac_add_12m4s_matches_affine X1 Y1 Z1 x2 y2 1 hZ1 one_ne_zero (by simpa using hx)
  rw [← jac_madd_eq_add_one] at h
  simpa using h

end AffineEquivalence

end JacobianMixedP256
