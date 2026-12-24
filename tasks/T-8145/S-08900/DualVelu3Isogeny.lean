import Mathlib.Tactic

/-!
# T-8145: Dual `3`-isogeny `ψ̂ : E_{-27 b} → E_b` and `ψ̂ ∘ ψ = [3]`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R386J0` proving:
1. `ECDLP.R386J0.H2`: for any `(X, Y)` on `E_{-27 b} : Y^2 = X^3 - 27 * b` over any `CommRing R`,
   proves the cleared-denominator dual `3`-isogeny identity
   `Y^2 * (X^3 + 216 * b)^2 = (X^3 - 108 * b)^3 + 729 * b * X^6`.
2. `ECDLP.R386J0.dual_velu3_affine_on_Eb`: over any `Field F` with `X ≠ 0` and `(3 : F) ≠ 0`,
   the affine map `ψ̂(X, Y) = ((X^3 - 108*b) / (9 * X^2), Y * (X^3 + 216*b) / (27 * X^3))`
   lands on `E_b : y^2 = x^3 + b`.
3. `ECDLP.R386J0.dual_comp_velu3_eq_mul3`: proves algebraically over any `Field F`
   (characteristic `≠ 2, 3`) that for any point `(x, y)` on `E_b : y^2 = x^3 + b`
   outside the `3`-torsion (`x ≠ 0`, `y ≠ 0`, `x^3 + 4 * b ≠ 0`),
   the composite `ψ̂(ψ(x, y))` equals `[2](x, y) + (x, y) = [3](x, y)` in BOTH `x` and `y`
   coordinates identically.
-/

namespace ECDLP.R386J0

/-- **T-8145 target theorem `ECDLP.R386J0.H2`**:
For any point `(X, Y)` on `E_{-27 b} : Y^2 = X^3 - 27 * b` over any commutative ring `R`,
`Y^2 * (X^3 + 216 * b)^2 = (X^3 - 108 * b)^3 + 729 * b * X^6`. -/
theorem H2 {R : Type*} [CommRing R] (X Y b : R) (hE' : Y ^ 2 = X ^ 3 - 27 * b) :
    Y ^ 2 * (X ^ 3 + 216 * b) ^ 2 = (X ^ 3 - 108 * b) ^ 3 + 729 * b * X ^ 6 := by
  rw [hE']
  ring

/-- Affine field-level dual `3`-isogeny `ψ̂ : E_{-27 b} → E_b`:
for `(X, Y)` on `Y^2 = X^3 - 27 * b` with `X ≠ 0` and `(3 : F) ≠ 0`,
`x'' = (X^3 - 108 * b) / (9 * X^2)` and `y'' = Y * (X^3 + 216 * b) / (27 * X^3)`
satisfy `y''^2 = x''^3 + b`. -/
theorem dual_velu3_affine_on_Eb {F : Type*} [Field F] (X Y b : F)
    (hE' : Y ^ 2 = X ^ 3 - 27 * b) (hX : X ≠ 0) (h3 : (3 : F) ≠ 0) :
    let x'' : F := (X ^ 3 - 108 * b) / (9 * X ^ 2)
    let y'' : F := Y * (X ^ 3 + 216 * b) / (27 * X ^ 3)
    y'' ^ 2 = x'' ^ 3 + b := by
  dsimp only
  have h9 : (9 : F) ≠ 0 := by
    have : (9 : F) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 * 9 := by norm_num
    rw [this]; exact mul_ne_zero h3 h9
  field_simp [hX, h9, h27]
  rw [hE']
  ring

/-- Exact endomorphism composition theorem `ψ̂ ∘ ψ = [3]` on `E_b : y^2 = x^3 + b`:
for any point `P = (x, y)` on `E_b` outside `E_b[3]` (`x ≠ 0`, `x^3 + 4*b ≠ 0`, `y ≠ 0`)
over a field `F` with `2 ≠ 0` and `3 ≠ 0`, the composite `ψ̂(ψ(x, y))` equals the
chord-and-tangent elliptic-curve triple `[2]P + P = [3]P` in both `x` and `y` coordinates. -/
theorem dual_comp_velu3_eq_mul3 {F : Type*} [Field F] (x y b : F)
    (hE : y ^ 2 = x ^ 3 + b)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hpsi3 : x ^ 3 + 4 * b ≠ 0) :
    -- Forward 3-isogeny ψ(x, y) = (X, Y)
    let X : F := (x ^ 3 + 4 * b) / x ^ 2
    let Y : F := y * (x ^ 3 - 8 * b) / x ^ 3
    -- Dual 3-isogeny ψ̂(X, Y) = (x_comp, y_comp)
    let x_comp : F := (X ^ 3 - 108 * b) / (9 * X ^ 2)
    let y_comp : F := Y * (X ^ 3 + 216 * b) / (27 * X ^ 3)
    -- Elliptic-curve doubling [2]P = (x2, y2) and addition [2]P + P = (x3, y3)
    let lam2 : F := 3 * x ^ 2 / (2 * y)
    let x2 : F := lam2 ^ 2 - 2 * x
    let y2 : F := lam2 * (x - x2) - y
    let lam3 : F := (y2 - y) / (x2 - x)
    let x3 : F := lam3 ^ 2 - x2 - x
    let y3 : F := lam3 * (x - x3) - y
    x_comp = x3 ∧ y_comp = y3 := by
  intro X Y x_comp y_comp lam2 x2 y2 lam3 x3 y3
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h6 : (6 : F) ≠ 0 := by
    have : (6 : F) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h2 h4
  have h9 : (9 : F) ≠ 0 := by
    have : (9 : F) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 * 9 := by norm_num
    rw [this]; exact mul_ne_zero h3 h9
  have hX : X ≠ 0 := div_ne_zero hpsi3 (pow_ne_zero 2 hx)
  -- Express x2 - x explicitly in terms of the 3-division polynomial 3*x*(x^3 + 4*b)
  have hx2_sub : x2 - x = -(3 * x * (x ^ 3 + 4 * b)) / (4 * y ^ 2) := by
    dsimp only [x2, lam2]
    field_simp [h2, h4, hy]
    rw [hE]
    ring
  have hx2_ne : x2 - x ≠ 0 := by
    rw [hx2_sub]
    refine div_ne_zero ?_ (mul_ne_zero h4 (pow_ne_zero 2 hy))
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h3 hx) hpsi3)
  -- Express x2, y2, lam3 as clean rational functions
  have hx2_eq : x2 = x * (x ^ 3 - 8 * b) / (4 * y ^ 2) := by
    dsimp only [x2, lam2]
    field_simp [h2, h4, hy]
    rw [hE]
    ring
  have hy2_sub : y2 - y = -(7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (8 * y ^ 3) := by
    dsimp only [y2]
    rw [hx2_eq]
    dsimp only [lam2]
    field_simp [h2, h4, h8, hy]
    have hy4 : y ^ 4 = (y ^ 2) ^ 2 := by ring
    rw [hy4, hE]
    ring
  have hlam3_eq : lam3 = (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) := by
    dsimp only [lam3]
    rw [hy2_sub, hx2_sub]
    field_simp [h2, h3, h4, h6, h8, hx, hy, hpsi3]
    ring
  set D : F := x ^ 3 + 4 * b with hD_def
  have hD : D ≠ 0 := hpsi3
  have hx_comp_form :
      x_comp = (x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3) /
        (9 * x ^ 2 * D ^ 2) := by
    dsimp only [x_comp, X]
    rw [← hD_def]
    field_simp [hx, h9, hD]
    rw [hD_def]
    ring
  have hy_comp_form :
      y_comp = y * (x ^ 3 - 8 * b) * (D ^ 3 + 216 * b * x ^ 6) /
        (27 * x ^ 3 * D ^ 3) := by
    dsimp only [y_comp, X, Y]
    rw [← hD_def]
    field_simp [hx, h27, hD]
  have hx_eq : x_comp = x3 := by
    rw [hx_comp_form]
    dsimp only [x3]
    rw [hlam3_eq, hx2_eq]
    field_simp [h2, h3, h4, h6, h9, hx, hy, hD]
    rw [hD_def, hE]
    ring
  refine ⟨hx_eq, ?_⟩
  dsimp only [y3]
  rw [hy_comp_form, ← hx_eq, hx_comp_form, hlam3_eq]
  field_simp [h2, h3, h6, h9, h27, hx, hy, hD]
  rw [hD_def, hE]
  ring

end ECDLP.R386J0
