import Mathlib.Tactic

/-!
# T-9468 (`ECDLP.R972J0.H2`): `x = 0` `3`-Torsion Doubling/Negation `[2](0, y) = (0, -y)` on `E_b`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R972J0` (Wave `R972` on `T-0104`):
1. Exact reduction contract `ECDLP.R972J0.H2`: over any `[Field F]` with `(2 : F) ≠ 0`, `y ≠ 0`,
   and `lam * (2 * y) = 3 * (0 : F) ^ 2`, proves `lam = 0`, `lam ^ 2 - 2 * 0 = 0`, and
   `lam * (0 - (lam ^ 2 - 2 * 0)) - y = -y` (i.e., `[2](0, y) = (0, -y)`).
2. Exact curve membership `(0, y) ∈ E_b ↔ y^2 = b`, explicit `dblX`/`dblY` specialization at `x = 0`,
   exact fixed-point characterization `phi(x, y) = (x, y) ↔ x = 0` (for `ω ≠ 1`), vertical-line
   addition cancellation `[2](0, y) + (0, y) = O`, `3`-division polynomial root `psi3 b 0 = 0`,
   inversion-free Jacobian doubling `(0, y, 1) ↦ (0, -8*y^4, 2*y)` projecting to `(0, -y)`, and
   the `j = 0` tangent-line horizontal-slope characterization.
-/

namespace ECDLP.R972J0

/-- Exact reduction contract `ECDLP.R972J0.H2`: tangent-line doubling of `(0, y)` on `E_b : y^2 = x^3 + b`
over any `[Field F]` (`2 ≠ 0`, `y ≠ 0`) has zero slope `lam = 0` and maps `(0, y)` to `(0, -y)`. -/
theorem H2 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {y lam : F}
    (hy : y ≠ 0) (hlam : lam * (2 * y) = 3 * (0 : F) ^ 2) :
    lam = 0 ∧ lam ^ 2 - 2 * 0 = 0 ∧ lam * (0 - (lam ^ 2 - 2 * 0)) - y = -y := by
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have h0 : lam * (2 * y) = 0 := by
    simpa using hlam
  have hlam0 : lam = 0 := (mul_eq_zero.mp h0).resolve_right h2y
  refine ⟨hlam0, ?_, ?_⟩ <;> simp [hlam0]

/-- Curve membership characterization at `x = 0`: `(0, y)` lies on `E_b : y^2 = x^3 + b`
if and only if `y^2 = b` (so `x = 0` `3`-torsion points exist over `F` iff `b` is a nonzero square). -/
theorem x0_on_curve_iff {R : Type*} [CommRing R] (b y : R) :
    y ^ 2 = (0 : R) ^ 3 + b ↔ y ^ 2 = b := by
  simp

/-- Both `(0, y)` and its negation `(0, -y)` lie on `E_b` whenever `y^2 = b`. -/
theorem x0_neg_on_curve {R : Type*} [CommRing R] {b y : R} (hy : y ^ 2 = b) :
    (-y) ^ 2 = (0 : R) ^ 3 + b := by
  linear_combination hy

/-- Explicit `j = 0` rational doubling formulas `dblX` and `dblY` specialize at `x = 0`
to `(0, -y)` whenever `y^2 = b`, `2 ≠ 0`, and `y ≠ 0`. -/
theorem x0_rational_dbl {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {b y : F}
    (hb : y ^ 2 = b) (hy : y ≠ 0) :
    (0 : F) * ((0 : F) ^ 3 - 8 * b) / (4 * ((0 : F) ^ 3 + b)) = 0 ∧
    ((0 : F) ^ 6 + 20 * b * (0 : F) ^ 3 - 8 * b ^ 2) / (8 * y * ((0 : F) ^ 3 + b)) = -y := by
  have hb_ne : b ≠ 0 := by
    rw [← hb]
    exact pow_ne_zero 2 hy
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * (2 * 2) := by ring
    rw [this]
    exact mul_ne_zero h2 (mul_ne_zero h2 h2)
  have hden : 8 * y * ((0 : F) ^ 3 + b) ≠ 0 := by
    simpa using mul_ne_zero (mul_ne_zero h8 hy) hb_ne
  constructor
  · simp
  · rw [div_eq_iff hden]
    linear_combination 8 * b * hb

/-- Exact CM fixed-point characterization: for `ω ≠ 1`, `φ(x, y) = (ω * x, y)` fixes `(x, y)`
if and only if `x = 0`. In particular, `(0, y)` is fixed by `φ` and its `G_6`-orbit has size 2
(`{(0, y), (0, -y)}`) rather than 6. -/
theorem phi_fixed_iff_x0 {F : Type*} [Field F] {ω x y : F} (hω : ω ≠ 1) :
    (ω * x = x ∧ y = y) ↔ x = 0 := by
  constructor
  · intro ⟨hx, _⟩
    have hfac : (ω - 1) * x = 0 := by linear_combination hx
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω)
  · intro hx
    subst hx
    simp

/-- Vertical-line cancellation witnessing `[3](0, y) = [2](0, y) + (0, y) = O`:
`(0, -y)` and `(0, y)` share `x = 0` and satisfy `(-y) + y = 0` (and are distinct when `2 ≠ 0, y ≠ 0`). -/
theorem x0_three_torsion_vertical {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {y : F} (hy : y ≠ 0) :
    (-y) + y = 0 ∧ -y ≠ y := by
  refine ⟨neg_add_cancel y, ?_⟩
  intro heq
  have h2y : 2 * y = 0 := by linear_combination -heq
  exact mul_ne_zero h2 hy h2y

/-- The `j = 0` `3`-division polynomial `ψ_3(x) = 3 * x * (x^3 + 4*b)` vanishes at `x = 0`. -/
theorem x0_psi3_root {R : Type*} [CommRing R] (b : R) :
    3 * (0 : R) * ((0 : R) ^ 3 + 4 * b) = 0 := by
  ring

/-- Inversion-free Jacobian doubling of `(0, y, 1)` on `E_b` (`a = 0`) produces
`(X3, Y3, Z3) = (0, -8*y^4, 2*y)`, which satisfies the Jacobian curve equation `Y3^2 = X3^3 + b*Z3^6`
over any `[CommRing R]` and projects to affine `(0, -y)` over any `[Field F]` (`2 ≠ 0, y ≠ 0`). -/
theorem x0_jacobian_dbl_commRing {R : Type*} [CommRing R] {b y : R} (hb : y ^ 2 = b) :
    let S := 4 * (0 : R) * y ^ 2
    let M := 3 * (0 : R) ^ 2
    let X3 := M ^ 2 - 2 * S
    let Y3 := M * (S - X3) - 8 * y ^ 4
    let Z3 := 2 * y * 1
    X3 = 0 ∧ Y3 = -8 * y ^ 4 ∧ Z3 = 2 * y ∧ Y3 ^ 2 = X3 ^ 3 + b * Z3 ^ 6 := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  linear_combination 64 * y ^ 6 * hb

theorem x0_jacobian_dbl_proj {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {y : F} (hy : y ≠ 0) :
    (0 : F) / (2 * y) ^ 2 = 0 ∧ (-8 * y ^ 4) / (2 * y) ^ 3 = -y := by
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  constructor
  · exact zero_div _
  · rw [div_eq_iff (pow_ne_zero 3 h2y)]
    ring

/-- Uniqueness of horizontal tangent on `E_b`: over any `[Field F]` with `(3 : F) ≠ 0`,
`lam * (2 * y) = 3 * x^2` yields `lam = 0` if and only if `x = 0`. -/
theorem tangent_zero_iff_x0 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {x y lam : F} (hy : y ≠ 0) (hlam : lam * (2 * y) = 3 * x ^ 2) :
    lam = 0 ↔ x = 0 := by
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  constructor
  · intro hl
    rw [hl, zero_mul] at hlam
    have hx2 : x ^ 2 = 0 := (mul_eq_zero.mp hlam.symm).resolve_left h3
    exact (mul_eq_zero.mp (by simpa [sq] using hx2)).elim id id
  · intro hx
    rw [hx] at hlam
    have h0 : lam * (2 * y) = 0 := by simpa using hlam
    exact (mul_eq_zero.mp h0).resolve_right h2y

end ECDLP.R972J0
