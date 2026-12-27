import Mathlib.Tactic

namespace ECDLP.R981

/-- Semaev's third summation polynomial for the j = 0 curve `y^2 = x^3 + b`,
in the elementary-symmetric form
`(x1*x2 + x2*x3 + x3*x1)^2 - 4*(x1 + x2 + x3)*(x1*x2*x3 + b)`. -/
def semaev3 {K : Type*} [Field K] (b x1 x2 x3 : K) : K :=
  (x1 * x2 + x2 * x3 + x3 * x1) ^ 2 - 4 * (x1 + x2 + x3) * (x1 * x2 * x3 + b)

/-- The affine j = 0 curve equation `y^2 = x^3 + b`. -/
def OnJ0 {K : Type*} [Field K] (b x y : K) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- x-coordinate of the tangent-line doubling formula on `y^2 = x^3 + b`:
the slope is `3*x^2 / (2*y)`, and the doubled x-coordinate is
`slope^2 - 2*x`. -/
def dblX {K : Type*} [Field K] (x y : K) : K :=
  (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x

/-- The three statements of R981 Step 3, bundled as `H3 K`:
the diagonal specialization of `semaev3`, the exact doubling-root
equivalence, and the 3-division-polynomial collapse on the full diagonal. -/
def H3 (K : Type*) [Field K] : Prop :=
  (∀ b x X : K, semaev3 b x x X = -4 * (x ^ 3 + b) * X + x * (x ^ 3 - 8 * b)) ∧
  (∀ b x y X : K, (2 : K) ≠ 0 → y ≠ 0 → OnJ0 b x y →
    (semaev3 b x x X = 0 ↔ X = dblX x y)) ∧
  (∀ b x : K, semaev3 b x x x = -3 * x * (x ^ 3 + 4 * b))

/-- Diagonal specialization: with the first two roots equal, `semaev3`
is affine linear in the third root `X`. This is a polynomial identity,
valid over any field with no hypotheses. -/
theorem semaev3_diag {K : Type*} [Field K] (b x X : K) :
    semaev3 b x x X = -4 * (x ^ 3 + b) * X + x * (x ^ 3 - 8 * b) := by
  unfold semaev3
  ring

/-- Full diagonal: `semaev3 b x x x` collapses to `-3*x*(x^3 + 4*b)`,
so (away from characteristic 3) its roots are `x = 0` and the
3-torsion x-coordinates `x^3 = -4*b`. Polynomial identity, any field. -/
theorem semaev3_diag_diag {K : Type*} [Field K] (b x : K) :
    semaev3 b x x x = -3 * x * (x ^ 3 + 4 * b) := by
  unfold semaev3
  ring

/-- On the curve with `y ≠ 0` and `2 ≠ 0`, the doubling x-coordinate
equals `x*(x^3 - 8*b) / (4*(x^3 + b))`; note `x^3 + b = y^2 ≠ 0`. -/
theorem dblX_eq {K : Type*} [Field K] {b x y : K}
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hOn : OnJ0 b x y) :
    dblX x y = x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) := by
  have hy2 : y ^ 2 = x ^ 3 + b := hOn
  have hden : x ^ 3 + b ≠ 0 := by
    rw [← hy2]
    exact pow_ne_zero 2 hy
  have h4 : (4 : K) ≠ 0 := by
    have h44 : (4 : K) = 2 * 2 := by norm_num
    rw [h44]
    exact mul_ne_zero h2 h2
  have step1 : dblX x y = (9 * x ^ 4 - 8 * x * y ^ 2) / (4 * y ^ 2) := by
    unfold dblX
    field_simp
    ring
  have step2 : (9 * x ^ 4 - 8 * x * y ^ 2) / (4 * y ^ 2)
      = x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) := by
    rw [hy2]
    field_simp
    ring
  rw [step1, step2]

/-- Exact doubling-root equivalence: for an on-curve point with `y ≠ 0`
in characteristic other than 2, the diagonal Semaev equation
`semaev3 b x x X = 0` holds if and only if `X` is the doubled
x-coordinate `dblX x y`. The coefficient `-4*(x^3 + b) = -4*y^2` of `X`
is nonzero, so the affine equation has exactly this one root. -/
theorem semaev3_diag_root_iff {K : Type*} [Field K] {b x y X : K}
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hOn : OnJ0 b x y) :
    semaev3 b x x X = 0 ↔ X = dblX x y := by
  have hy2 : y ^ 2 = x ^ 3 + b := hOn
  have hden : x ^ 3 + b ≠ 0 := by
    rw [← hy2]
    exact pow_ne_zero 2 hy
  have h4 : (4 : K) ≠ 0 := by
    have h44 : (4 : K) = 2 * 2 := by norm_num
    rw [h44]
    exact mul_ne_zero h2 h2
  rw [dblX_eq h2 hy hOn, semaev3_diag]
  constructor
  · intro h
    field_simp
    linear_combination -h
  · intro h
    rw [h]
    field_simp
    ring

/-- R981 Step 3 (`H3 K`) holds over every field `K`. -/
theorem H3_proved (K : Type*) [Field K] : H3 K := by
  refine ⟨fun b x X => semaev3_diag b x X, ?_, fun b x => semaev3_diag_diag b x⟩
  intro b x y X h2 hy hOn
  exact semaev3_diag_root_iff h2 hy hOn

end ECDLP.R981
