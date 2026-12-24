import Mathlib.Tactic

/-!
# T-8298 companion: `madd-2007-bl` (4, 8, 2)-scaling equivalence to Co-Z Jacobian addition

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R398J0`.

Proves `ECDLP.R398J0.H1`: for all `X1 Y1 Z1 x2 y2 : ℤ`, the Bernstein–Lange
mixed Jacobian-affine addition formula `madd-2007-bl` produces
`(X3, Y3, Z3) = (4 * X_std, 8 * Y_std, 2 * Z1 * H)` identically.

Companion theorems generalize `H1` to any commutative ring `R`, certify exact
Jacobian projective equivalence `(X3 : Y3 : Z3) ~ (X_std : Y_std : Z_std)`,
and certify exact Co-Z Jacobian form `X3 = r^2 - X1' - X2'`,
`Y3 = r * (X1' - X3) - Y1'` at shared `Z' = Z3 = 2 * Z1 * H`.
-/

namespace ECDLP.R398J0

/-- Standard mixed Jacobian + affine (`Z2 = 1`) addition coordinates
`(X_std, Y_std, Z_std)`. -/
def maddStd {R : Type*} [CommRing R] (X1 Y1 Z1 x2 y2 : R) : R × R × R :=
  let Z1Z1 := Z1 ^ 2
  let U2 := x2 * Z1Z1
  let S2 := y2 * Z1 * Z1Z1
  let H := U2 - X1
  let Rstd := S2 - Y1
  let HH := H ^ 2
  let HHH := H * HH
  let Xstd := Rstd ^ 2 - HHH - 2 * X1 * HH
  let Ystd := Rstd * (X1 * HH - Xstd) - Y1 * HHH
  let Zstd := Z1 * H
  (Xstd, Ystd, Zstd)

/-- Bernstein–Lange `madd-2007-bl` mixed Jacobian + affine (`Z2 = 1`) addition
coordinates `(X3, Y3, Z3)`. -/
def madd2007Bl {R : Type*} [CommRing R] (X1 Y1 Z1 x2 y2 : R) : R × R × R :=
  let Z1Z1 := Z1 ^ 2
  let U2 := x2 * Z1Z1
  let S2 := y2 * Z1 * Z1Z1
  let H := U2 - X1
  let HH := H ^ 2
  let I := 4 * HH
  let J := H * I
  let r := 2 * (S2 - Y1)
  let V := X1 * I
  let X3 := r ^ 2 - J - 2 * V
  let Y3 := r * (V - X3) - 2 * Y1 * J
  let Z3 := (Z1 + H) ^ 2 - Z1Z1 - HH
  (X3, Y3, Z3)

/-- **T-8298 target theorem `ECDLP.R398J0.H1`**: for all `X1 Y1 Z1 x2 y2 : ℤ`,
`madd-2007-bl` produces `(4 * X_std, 8 * Y_std, 2 * Z1 * H)` identically. -/
theorem H1 (X1 Y1 Z1 x2 y2 : ℤ) :
    let H : ℤ := x2 * Z1 ^ 2 - X1
    let std := maddStd X1 Y1 Z1 x2 y2
    let bl := madd2007Bl X1 Y1 Z1 x2 y2
    bl.1 = 4 * std.1 ∧
    bl.2.1 = 8 * std.2.1 ∧
    bl.2.2 = 2 * Z1 * H := by
  intro H std bl
  dsimp only [H, std, bl, maddStd, madd2007Bl]
  refine ⟨by ring, by ring, by ring⟩

/-- Ring-generic version of `H1` over any commutative ring `R`. -/
theorem madd2007Bl_eq_scale_std {R : Type*} [CommRing R] (X1 Y1 Z1 x2 y2 : R) :
    let std := maddStd X1 Y1 Z1 x2 y2
    let bl := madd2007Bl X1 Y1 Z1 x2 y2
    bl = (4 * std.1, 8 * std.2.1, 2 * std.2.2) := by
  intro std bl
  dsimp only [std, bl, maddStd, madd2007Bl]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- Exact Jacobian weighted `(2, 3, 1)` projective equivalence between
`madd-2007-bl` and standard mixed Jacobian addition:
`X3 * Z_std^2 = X_std * Z3^2` and `Y3 * Z_std^3 = Y_std * Z3^3`. -/
theorem madd2007Bl_jacobian_equiv {R : Type*} [CommRing R] (X1 Y1 Z1 x2 y2 : R) :
    let std := maddStd X1 Y1 Z1 x2 y2
    let bl := madd2007Bl X1 Y1 Z1 x2 y2
    bl.1 * std.2.2 ^ 2 = std.1 * bl.2.2 ^ 2 ∧
    bl.2.1 * std.2.2 ^ 3 = std.2.1 * bl.2.2 ^ 3 := by
  intro std bl
  have h := madd2007Bl_eq_scale_std X1 Y1 Z1 x2 y2
  dsimp only [std, bl] at h ⊢
  rw [h]
  constructor <;> ring

/-- Exact Co-Z Jacobian formulation of `madd-2007-bl`: lifting both inputs to the
common Z-coordinate `Z' = Z3 = 2 * Z1 * H` gives
`P1' = (X1', Y1', Z') = (4 * X1 * H^2, 8 * Y1 * H^3, 2 * Z1 * H)` and
`P2' = (X2', Y2', Z') = (4 * U2 * H^2, 8 * S2 * H^3, 2 * Z1 * H)`,
with `X3 = r^2 - X1' - X2'`, `Y3 = r * (X1' - X3) - Y1'`, and `Z3 = Z'`. -/
theorem madd2007Bl_coz_form {R : Type*} [CommRing R] (X1 Y1 Z1 x2 y2 : R) :
    let U2 := x2 * Z1 ^ 2
    let S2 := y2 * Z1 * Z1 ^ 2
    let H := U2 - X1
    let r := 2 * (S2 - Y1)
    let X1' := 4 * X1 * H ^ 2
    let Y1' := 8 * Y1 * H ^ 3
    let X2' := 4 * U2 * H ^ 2
    let Z' := 2 * Z1 * H
    let bl := madd2007Bl X1 Y1 Z1 x2 y2
    bl.1 = r ^ 2 - X1' - X2' ∧
    bl.2.1 = r * (X1' - bl.1) - Y1' ∧
    bl.2.2 = Z' ∧
    X1' * Z1 ^ 2 = X1 * Z' ^ 2 ∧
    Y1' * Z1 ^ 3 = Y1 * Z' ^ 3 ∧
    X2' = x2 * Z' ^ 2 ∧
    8 * S2 * H ^ 3 = y2 * Z' ^ 3 := by
  intro U2 S2 H r X1' Y1' X2' Z' bl
  dsimp only [U2, S2, H, r, X1', Y1', X2', Z', bl, madd2007Bl]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

end ECDLP.R398J0
