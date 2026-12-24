import Mathlib.Tactic

/-!
# T-8300 companion: β^3 = 1 CM φ-equivariance of `madd-2007-bl` mixed addition

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R398J0`.

Proves `ECDLP.R398J0.H3`: over any commutative ring `R`, whenever `β^3 = 1`,
applying Bernstein–Lange `madd-2007-bl` to `(β * X1, Y1, Z1)` and `(β * x2, y2)`
leaves `X3` and `Y3` invariant and scales `Z3 ↦ β * Z3`, which is projectively
equivalent in weighted `(2, 3, 1)` Jacobian coordinates to `(β * X3, Y3, Z3) =
φ(X3, Y3, Z3)`.

Companion theorems prove `φ^2`-equivariance (`β^2`), field-level affine
`φ`-equivariance `X3' / Z3'^2 = β * (X3 / Z3^2)` and `Y3' / Z3'^3 = Y3 / Z3^3`,
and `j = 0` Jacobian curve preservation for both `(β * X, Y, Z)` and `(X, Y, β * Z)`.
-/

namespace ECDLP.R398J0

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

/-- **T-8300 target theorem `ECDLP.R398J0.H3`**: whenever `β^3 = 1`,
`madd-2007-bl` on `(β * X1, Y1, Z1)` and `(β * x2, y2)` leaves `X3` and `Y3`
invariant, scales `Z3 ↦ β * Z3`, and satisfies weighted `(2, 3, 1)` Jacobian
projective equivalence with `φ(X3, Y3, Z3) = (β * X3, Y3, Z3)`. -/
theorem H3 {R : Type*} [CommRing R] (β X1 Y1 Z1 x2 y2 : R)
    (hβ : β ^ 3 = 1) :
    let bl := madd2007Bl X1 Y1 Z1 x2 y2
    let blφ := madd2007Bl (β * X1) Y1 Z1 (β * x2) y2
    blφ.1 = bl.1 ∧
    blφ.2.1 = bl.2.1 ∧
    blφ.2.2 = β * bl.2.2 ∧
    blφ.1 * bl.2.2 ^ 2 = (β * bl.1) * blφ.2.2 ^ 2 ∧
    blφ.2.1 * bl.2.2 ^ 3 = bl.2.1 * blφ.2.2 ^ 3 := by
  intro bl blφ
  have hX : blφ.1 = bl.1 := by
    dsimp only [bl, blφ, madd2007Bl]
    linear_combination (-4 * (x2 * Z1 ^ 2 - X1) ^ 3 - 8 * X1 * (x2 * Z1 ^ 2 - X1) ^ 2) * hβ
  have hY : blφ.2.1 = bl.2.1 := by
    dsimp only [bl, blφ, madd2007Bl]
    linear_combination
      (2 * (y2 * Z1 * Z1 ^ 2 - Y1) *
          (4 * (x2 * Z1 ^ 2 - X1) ^ 3 + 12 * X1 * (x2 * Z1 ^ 2 - X1) ^ 2) -
        8 * Y1 * (x2 * Z1 ^ 2 - X1) ^ 3) * hβ
  have hZ : blφ.2.2 = β * bl.2.2 := by
    dsimp only [bl, blφ, madd2007Bl]
    ring
  refine ⟨hX, hY, hZ, ?_, ?_⟩
  · rw [hX, hZ]
    linear_combination -bl.1 * bl.2.2 ^ 2 * hβ
  · rw [hY, hZ]
    linear_combination -bl.2.1 * bl.2.2 ^ 3 * hβ

/-- `φ^2`-equivariance: since `(β^2)^3 = 1`, `madd-2007-bl` on `(β^2 * X1, Y1, Z1)`
and `(β^2 * x2, y2)` leaves `X3, Y3` invariant and scales `Z3 ↦ β^2 * Z3`. -/
theorem madd2007Bl_phi2_equivariance {R : Type*} [CommRing R] (β X1 Y1 Z1 x2 y2 : R)
    (hβ : β ^ 3 = 1) :
    let bl := madd2007Bl X1 Y1 Z1 x2 y2
    let blφ2 := madd2007Bl (β ^ 2 * X1) Y1 Z1 (β ^ 2 * x2) y2
    blφ2.1 = bl.1 ∧
    blφ2.2.1 = bl.2.1 ∧
    blφ2.2.2 = β ^ 2 * bl.2.2 := by
  have hβ2 : (β ^ 2) ^ 3 = 1 := by
    calc
      (β ^ 2) ^ 3 = (β ^ 3) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hβ]
      _ = 1 := one_pow 2
  have h := H3 (β ^ 2) X1 Y1 Z1 x2 y2 hβ2
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Field-level affine `φ`-equivariance: for `β^3 = 1` and `Z3 ≠ 0`,
`X3' / Z3'^2 = β * (X3 / Z3^2)` and `Y3' / Z3'^3 = Y3 / Z3^3`. -/
theorem madd2007Bl_phi_affine_equiv {F : Type*} [Field F] (β X1 Y1 Z1 x2 y2 : F)
    (hβ : β ^ 3 = 1)
    (hZ3 : (madd2007Bl X1 Y1 Z1 x2 y2).2.2 ≠ 0) :
    let bl := madd2007Bl X1 Y1 Z1 x2 y2
    let blφ := madd2007Bl (β * X1) Y1 Z1 (β * x2) y2
    blφ.2.2 ≠ 0 ∧
    blφ.1 / blφ.2.2 ^ 2 = β * (bl.1 / bl.2.2 ^ 2) ∧
    blφ.2.1 / blφ.2.2 ^ 3 = bl.2.1 / bl.2.2 ^ 3 := by
  intro bl blφ
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0] at hβ
    norm_num at hβ
  have h := H3 β X1 Y1 Z1 x2 y2 hβ
  have hZφ : blφ.2.2 ≠ 0 := by
    rw [h.2.2.1]
    exact mul_ne_zero hβ0 hZ3
  refine ⟨hZφ, ?_, ?_⟩
  · rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero 2 hZφ) (pow_ne_zero 2 hZ3)]
    exact h.2.2.2.1
  · rw [h.2.1, h.2.2.1, mul_pow, hβ, one_mul]

/-- `j = 0` Jacobian curve preservation (`Y^2 = X^3 + b * Z^6`) under both
`(β * X, Y, Z)` and `(X, Y, β * Z)` when `β^3 = 1`. -/
theorem phi_preserves_j0_jac_curve {R : Type*} [CommRing R] (β b X Y Z : R)
    (hβ : β ^ 3 = 1)
    (hE : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    Y ^ 2 = (β * X) ^ 3 + b * Z ^ 6 ∧
    Y ^ 2 = X ^ 3 + b * (β * Z) ^ 6 := by
  constructor
  · linear_combination hE - X ^ 3 * hβ
  · linear_combination hE - b * Z ^ 6 * (β ^ 3 + 1) * hβ

end ECDLP.R398J0
