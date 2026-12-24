import Mathlib.Tactic

/-!
# T-8144: Explicit Vélu `3`-isogeny `ψ : E_b → E_{-27 b}` on `j = 0` curves

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R386J0` proving:
1. `ECDLP.R386J0.H1`: for any `(x, y)` on `E_b : y^2 = x^3 + b` over any `CommRing R`,
   proves the cleared-denominator Vélu `3`-isogeny identity
   `y^2 * (x^3 - 8*b)^2 = (x^3 + 4*b)^3 - 27*b*x^6`.
2. `ECDLP.R386J0.velu3_affine_on_target`: over any `Field F`, for `x ≠ 0` and
   `y^2 = x^3 + b`, the affine image `ψ(x, y) = ((x^3 + 4*b)/x^2, y*(x^3 - 8*b)/x^3)`
   lies on `E_{-27 b} : y'^2 = x'^3 - 27*b` and respects negation `ψ(x, -y) = (x', -y')`.
3. `ECDLP.R386J0.velu3_dual_isogeny_on_source`: applying the same Vélu `3`-isogeny to
   `E_{-27 b}` and rescaling by `(9, -27)` maps `E_{-27 b} → E_b` (dual `3`-isogeny `ψ̂`).
4. `ECDLP.R386J0.velu3_kernel_point_order3`: certifies that `(0, s)` with `s^2 = b` lies
   on `E_b` and has doubling `[2](0, s) = (0, -s) = -(0, s)`, i.e. exact order 3.
5. `ECDLP.R386J0.velu3_j0_automorphism_equivariance`: proves `ψ` is equivariant with
   the `j = 0` order-3 endomorphism `(x, y) ↦ (β * x, y)` whenever `β^3 = 1`.
-/

namespace ECDLP.R386J0

/-- **T-8144 target theorem `ECDLP.R386J0.H1`**:
For any point `(x, y)` on `E_b : y^2 = x^3 + b` over any commutative ring `R`,
the cleared-denominator Vélu `3`-isogeny identity holds:
`y^2 * (x^3 - 8 * b)^2 = (x^3 + 4 * b)^3 - 27 * b * x^6`. -/
theorem H1 {R : Type*} [CommRing R] (x y b : R) (hE : y ^ 2 = x ^ 3 + b) :
    y ^ 2 * (x ^ 3 - 8 * b) ^ 2 = (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
  rw [hE]
  ring

/-- Affine field-level Vélu `3`-isogeny `ψ : E_b → E_{-27 b}`:
for `x ≠ 0` on `y^2 = x^3 + b`, `x' = (x^3 + 4*b)/x^2` and `y' = y*(x^3 - 8*b)/x^3`
satisfy `y'^2 = x'^3 - 27*b`, and negation `(x, -y)` maps to `(x', -y')`. -/
theorem velu3_affine_on_target {F : Type*} [Field F] (x y b : F)
    (hE : y ^ 2 = x ^ 3 + b) (hx : x ≠ 0) :
    let x' : F := (x ^ 3 + 4 * b) / x ^ 2
    let y' : F := y * (x ^ 3 - 8 * b) / x ^ 3
    y' ^ 2 = x' ^ 3 - 27 * b ∧
    ((-y) * (x ^ 3 - 8 * b) / x ^ 3) = -y' := by
  dsimp only
  refine ⟨?_, by ring⟩
  have hH1 := H1 x y b hE
  field_simp [hx]
  linear_combination hH1

/-- Dual Vélu `3`-isogeny `ψ̂ : E_{-27 b} → E_b`:
for `(x', y')` on `y'^2 = x'^3 - 27*b` with `x' ≠ 0` and `(3 : F) ≠ 0`,
`x'' = (x'^3 - 108*b) / (9 * x'^2)` and `y'' = -y' * (x'^3 + 216*b) / (27 * x'^3)`
satisfy `y''^2 = x''^3 + b`. -/
theorem velu3_dual_isogeny_on_source {F : Type*} [Field F] (x' y' b : F)
    (hE' : y' ^ 2 = x' ^ 3 - 27 * b) (hx' : x' ≠ 0) (h3 : (3 : F) ≠ 0) :
    let x'' : F := (x' ^ 3 - 108 * b) / (9 * x' ^ 2)
    let y'' : F := -y' * (x' ^ 3 + 216 * b) / (27 * x' ^ 3)
    y'' ^ 2 = x'' ^ 3 + b := by
  dsimp only
  have h9 : (9 : F) ≠ 0 := by
    have : (9 : F) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 * 9 := by norm_num
    rw [this]; exact mul_ne_zero h3 h9
  field_simp [hx', h9, h27]
  rw [hE']
  ring

/-- Kernel characterization: the points `(0, ±s)` with `s^2 = b` lie on `E_b : y^2 = x^3 + b`
and satisfy the doubling equation `[2](0, s) = (0, -s) = -(0, s)`, certifying exact order 3. -/
theorem velu3_kernel_point_order3 {F : Type*} [Field F] (s b : F) (hs : s ^ 2 = b) :
    s ^ 2 = (0 : F) ^ 3 + b ∧
    (-s) ^ 2 = (0 : F) ^ 3 + b ∧
    (let lam : F := 3 * (0 : F) ^ 2 / (2 * s)
     let x2 : F := lam ^ 2 - 2 * 0
     let y2 : F := lam * (0 - x2) - s
     x2 = 0 ∧ y2 = -s) := by
  dsimp only
  refine ⟨by rw [hs]; ring, by rw [neg_sq, hs]; ring, ?_, ?_⟩ <;> simp

/-- Equivariance of the Vélu `3`-isogeny `ψ` with the `j = 0` order-3 endomorphism
`φ(x, y) = (β * x, y)` whenever `β^3 = 1` and `x ≠ 0`. -/
theorem velu3_j0_automorphism_equivariance {F : Type*} [Field F] (x y b β : F)
    (hx : x ≠ 0) (hβ3 : β ^ 3 = 1) :
    (((β * x) ^ 3 + 4 * b) / (β * x) ^ 2 = β * ((x ^ 3 + 4 * b) / x ^ 2)) ∧
    (y * ((β * x) ^ 3 - 8 * b) / (β * x) ^ 3 = y * (x ^ 3 - 8 * b) / x ^ 3) := by
  have hβ : β ≠ 0 := by
    intro h0
    rw [h0] at hβ3
    norm_num at hβ3
  constructor
  · field_simp [hx, hβ]
    rw [hβ3]
    ring
  · field_simp [hx, hβ]
    rw [hβ3]
    ring

end ECDLP.R386J0
