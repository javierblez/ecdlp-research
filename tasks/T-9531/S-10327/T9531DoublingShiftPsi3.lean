import Mathlib.Tactic

/-!
# T-9531: Exact Doubling-Shift Identity `x(2P) - x(P) = -ψ_3(x) / (4*y^2)` and 3-Torsion Characterization

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.DoublingShiftPsi3`:
Over any field `K` (`[Field K]`) with `(2 : K) ≠ 0`, defines:
- `OnCurve a b x y : Prop := y ^ 2 = x ^ 3 + a * x + b`,
- `psi3 a b x := 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2`,
- `dblX a x y := ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x`,
- `dblY a x y := ((3 * x ^ 2 + a) / (2 * y)) * (x - dblX a x y) - y`.

Proves:
1. Exact doubling-shift identity `dblX a x y - x = -psi3 a b x / (4 * y ^ 2)` (plus CommRing form).
2. Exact 3-torsion characterizations `dblX a x y = x ↔ psi3 a b x = 0` and
   `(dblX a x y = x ∧ dblY a x y = -y) ↔ psi3 a b x = 0`.
3. `j = 0` specialization: `psi3 0 b x = 3 * x * (x ^ 3 + 4 * b)`, `dblX 0 0 y = 0`, `dblY 0 0 y = -y`,
   exact root classification `psi3 0 b x = 0 ↔ x = 0 ∨ x ^ 3 = -4 * b` (for `3 ≠ 0`),
   and weight-1 CM equivariance `psi3 0 b (w * x) = w * psi3 0 b x`.
4. Companion `j = 1728` evenness, `(0, y)` 3-torsion iff `a = 0`, and weight-8 Weierstrass covariance.
-/

namespace ECDLP.DoublingShiftPsi3

/-- Short Weierstrass curve predicate `E_{a,b} : y^2 = x^3 + a * x + b`. -/
def OnCurve {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Third division polynomial `ψ_3(a, b, x) = 3*x^4 + 6*a*x^2 + 12*b*x - a^2`. -/
def psi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- Affine doubling `x`-coordinate `dblX(a, x, y) = ((3*x^2 + a) / (2*y))^2 - 2*x`. -/
def dblX {K : Type*} [Field K] (a x y : K) : K :=
  ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x

/-- Affine doubling `y`-coordinate `dblY(a, x, y) = ((3*x^2 + a) / (2*y)) * (x - dblX) - y`. -/
def dblY {K : Type*} [Field K] (a x y : K) : K :=
  ((3 * x ^ 2 + a) / (2 * y)) * (x - dblX a x y) - y

/-! ### Part 1: Exact doubling-shift identity -/

/-- Unconditional `[CommRing R]` cleared-denominator doubling-shift identity:
if `y^2 = x^3 + a*x + b`, then `(3*x^2 + a)^2 - 12*x*y^2 = -psi3 a b x`. -/
theorem dbl_shift_commRing {R : Type*} [CommRing R] {a b x y : R}
    (hcurve : OnCurve a b x y) :
    (3 * x ^ 2 + a) ^ 2 - 12 * x * y ^ 2 = -psi3 a b x := by
  unfold OnCurve at hcurve
  unfold psi3
  linear_combination -12 * x * hcurve

/-- Helper: `4 * y^2 ≠ 0` whenever `(2 : K) ≠ 0` and `y ≠ 0`. -/
theorem four_mul_sq_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {y : K} (hy : y ≠ 0) :
    (4 : K) * y ^ 2 ≠ 0 := by
  have h2y : (2 : K) * y ≠ 0 := mul_ne_zero h2 hy
  have hsq : (4 : K) * y ^ 2 = ((2 : K) * y) ^ 2 := by ring
  rw [hsq]
  exact pow_ne_zero 2 h2y

/-- Theorem 1 (Exact doubling-shift identity):
over any `[Field K]` with `(2 : K) ≠ 0`, if `OnCurve a b x y` and `y ≠ 0`, then
`dblX a x y - x = -psi3 a b x / (4 * y ^ 2)`. -/
theorem dblX_sub_x {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b x y : K}
    (hcurve : OnCurve a b x y) (hy : y ≠ 0) :
    dblX a x y - x = -psi3 a b x / (4 * y ^ 2) := by
  unfold dblX
  have h4y2 : (4 : K) * y ^ 2 ≠ 0 := four_mul_sq_ne_zero h2 hy
  have hnum : (3 * x ^ 2 + a) ^ 2 - 12 * x * y ^ 2 = -psi3 a b x :=
    dbl_shift_commRing hcurve
  have h4eq : ((2 : K) * y) ^ 2 = 4 * y ^ 2 := by ring
  rw [div_pow, h4eq]
  apply (eq_div_iff h4y2).mpr
  calc
    (((3 * x ^ 2 + a) ^ 2 / (4 * y ^ 2) - 2 * x) - x) * (4 * y ^ 2)
      = (3 * x ^ 2 + a) ^ 2 / (4 * y ^ 2) * (4 * y ^ 2) - 3 * x * (4 * y ^ 2) := by ring
    _ = (3 * x ^ 2 + a) ^ 2 - 3 * x * (4 * y ^ 2) := by rw [div_mul_cancel₀ _ h4y2]
    _ = (3 * x ^ 2 + a) ^ 2 - 12 * x * y ^ 2 := by ring
    _ = -psi3 a b x := hnum

/-- Rational duplication formula `dblX a x y = (x^4 - 2*a*x^2 - 8*b*x + a^2) / (4 * y^2)`. -/
theorem dblX_eq_rational {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b x y : K}
    (hcurve : OnCurve a b x y) (hy : y ≠ 0) :
    dblX a x y = (x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2) / (4 * y ^ 2) := by
  have hshift := dblX_sub_x h2 hcurve hy
  have h4y2 : (4 : K) * y ^ 2 ≠ 0 := four_mul_sq_ne_zero h2 hy
  unfold OnCurve at hcurve
  apply (eq_div_iff h4y2).mpr
  have hmul : (dblX a x y - x) * (4 * y ^ 2) = -psi3 a b x := by
    rw [hshift, div_mul_cancel₀ _ h4y2]
  unfold psi3 at hmul
  linear_combination hmul + 4 * x * hcurve

/-- Curve-denominator form: `dblX a x y - x = -psi3 a b x / (4 * (x^3 + a*x + b))`. -/
theorem dblX_sub_x_curve_den {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b x y : K}
    (hcurve : OnCurve a b x y) (hy : y ≠ 0) :
    dblX a x y - x = -psi3 a b x / (4 * (x ^ 3 + a * x + b)) := by
  have hshift := dblX_sub_x h2 hcurve hy
  unfold OnCurve at hcurve
  rwa [← hcurve]

/-! ### Part 2: 3-torsion characterization (`2P = -P` iff `ψ_3(x) = 0`) -/

/-- Theorem 2a (3-torsion `x`-coordinate characterization):
under `OnCurve a b x y`, `2 ≠ 0`, `y ≠ 0`, we have `dblX a x y = x ↔ psi3 a b x = 0`. -/
theorem dblX_eq_x_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b x y : K}
    (hcurve : OnCurve a b x y) (hy : y ≠ 0) :
    dblX a x y = x ↔ psi3 a b x = 0 := by
  have hshift := dblX_sub_x h2 hcurve hy
  have h4y2 : (4 : K) * y ^ 2 ≠ 0 := four_mul_sq_ne_zero h2 hy
  constructor
  · intro heq
    have h0 : -psi3 a b x / (4 * y ^ 2) = 0 := by
      rw [← hshift, heq, sub_self]
    have hneg : -psi3 a b x = 0 := (div_eq_zero_iff.mp h0).resolve_right h4y2
    exact neg_eq_zero.mp hneg
  · intro hpsi
    have h0 : dblX a x y - x = 0 := by
      rw [hshift, hpsi, neg_zero, zero_div]
    exact sub_eq_zero.mp h0

/-- Whenever `dblX a x y = x`, the doubling `y`-coordinate automatically satisfies `dblY a x y = -y`,
so `[2](x, y) = (x, -y) = -(x, y)` (i.e., `[3](x, y) = O`). -/
theorem dblY_eq_neg_of_dblX_eq_x {K : Type*} [Field K] {a x y : K}
    (hx : dblX a x y = x) :
    dblY a x y = -y := by
  unfold dblY
  rw [hx]
  ring

/-- Theorem 2b (Full affine 3-torsion point characterization):
for `(x, y)` on `E_{a,b}` with `2 ≠ 0` and `y ≠ 0`, `[2]P = -P` iff `ψ_3(a, b, x) = 0`. -/
theorem three_torsion_iff_psi3_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b x y : K}
    (hcurve : OnCurve a b x y) (hy : y ≠ 0) :
    (dblX a x y = x ∧ dblY a x y = -y) ↔ psi3 a b x = 0 := by
  constructor
  · rintro ⟨hx, _⟩
    exact (dblX_eq_x_iff h2 hcurve hy).mp hx
  · intro hpsi
    have hx : dblX a x y = x := (dblX_eq_x_iff h2 hcurve hy).mpr hpsi
    exact ⟨hx, dblY_eq_neg_of_dblX_eq_x hx⟩

/-! ### Part 3: `j = 0` specialization (`a = 0`) and companion structural theorems -/

/-- Theorem 3a (`j = 0` factorization of `ψ_3`, unconditional over any `[CommRing R]`):
`psi3 0 b x = 3 * x * (x^3 + 4 * b)`. -/
theorem psi3_j0 {R : Type*} [CommRing R] (b x : R) :
    psi3 0 b x = 3 * x * (x ^ 3 + 4 * b) := by
  unfold psi3
  ring

/-- Theorem 3b (`j = 0` doubling at `x = 0`):
if `OnCurve 0 b 0 y`, `2 ≠ 0`, and `y ≠ 0`, then `dblX 0 0 y = 0` and `dblY 0 0 y = -y`. -/
theorem dblX_j0_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {b y : K}
    (hcurve : OnCurve 0 b 0 y) (hy : y ≠ 0) :
    dblX 0 0 y = 0 ∧ dblY 0 0 y = -y := by
  have hpsi : psi3 0 b 0 = 0 := by
    rw [psi3_j0]
    ring
  exact (three_torsion_iff_psi3_zero h2 hcurve hy).mpr hpsi

/-- Exact `j = 0` 3-torsion root classification over any field with `3 ≠ 0`:
`psi3 0 b x = 0 ↔ x = 0 ∨ x^3 = -4 * b`. -/
theorem psi3_j0_root_iff {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (b x : K) :
    psi3 0 b x = 0 ↔ x = 0 ∨ x ^ 3 = -4 * b := by
  rw [psi3_j0]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h3x | hcub
    · left
      exact (mul_eq_zero.mp h3x).resolve_left h3
    · right
      linear_combination hcub
  · rintro (rfl | hcub)
    · ring
    · have : x ^ 3 + 4 * b = 0 := by linear_combination hcub
      rw [this, mul_zero]

/-- Weight-1 CM endomorphism equivariance of `ψ_3` on `j = 0` curves (`w^2 + w + 1 = 0`). -/
theorem psi3_j0_phi_equiv {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 + w + 1 = 0)
    (b x : R) :
    psi3 0 b (w * x) = w * psi3 0 b x := by
  unfold psi3
  linear_combination 3 * x ^ 4 * w * (w - 1) * hw

/-- On a general short Weierstrass curve, `(0, y)` is 3-torsion iff `a = 0`. -/
theorem psi3_at_zero_iff_a_zero {K : Type*} [Field K] (a b : K) :
    psi3 a b 0 = 0 ↔ a = 0 := by
  unfold psi3
  constructor
  · intro h
    have ha2 : a ^ 2 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp (by simpa [sq] using ha2)).elim id id
  · rintro rfl
    ring

/-- Evenness of `ψ_3` on `j = 1728` curves (`b = 0`): `psi3 a 0 (-x) = psi3 a 0 x`. -/
theorem psi3_j1728_even {R : Type*} [CommRing R] (a x : R) :
    psi3 a 0 (-x) = psi3 a 0 x := by
  unfold psi3
  ring

/-- Weight-8 Weierstrass isomorphism covariance of `ψ_3`:
under `(a, b, x) ↦ (u^4 * a, u^6 * b, u^2 * x)`, `ψ_3` scales by `u^8`. -/
theorem psi3_weierstrass_scaling {R : Type*} [CommRing R] (u a b x : R) :
    psi3 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = u ^ 8 * psi3 a b x := by
  unfold psi3
  ring

end ECDLP.DoublingShiftPsi3
