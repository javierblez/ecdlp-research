import Mathlib.Tactic

/-!
# T-9609 (Wave R1078): Negation-Equivariance of Affine Tangent-Line Doubling on E_{a,b}

Standalone zero-sorry Lean 4 formalization in `namespace R1078` matching sibling verified
subtasks `T-9608` (`R1078.H1`) and `T-9610` (`R1078.H3`).

Proves `theorem h2_proof {K : Type*} [Field K] : R1078.H2 K`:
for any field `K` and `a, x, y : K` with `2 * y ≠ 0`,
  `dblX a x (-y) = dblX a x y ∧ dblY a x (-y) = -dblY a x y`,
alongside slope negation, curve closure at `-P`, 4-torsion characterization, weighted
isomorphism scaling equivariance, and a purely constructive `CommRing` companion.
-/

namespace R1078

/-- Point `(x, y)` lies on the short Weierstrass curve `y^2 = x^3 + a*x + b`. -/
def OnWeier {K : Type*} [Field K] (a b x y : K) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Tangent-line slope at `(x, y)`. -/
def dblSlope {K : Type*} [Field K] (a x y : K) : K :=
  (3 * x ^ 2 + a) / (2 * y)

/-- x-coordinate of the doubled point `[2](x, y)`. -/
def dblX {K : Type*} [Field K] (a x y : K) : K :=
  dblSlope a x y ^ 2 - 2 * x

/-- y-coordinate of the doubled point `[2](x, y)`. -/
def dblY {K : Type*} [Field K] (a x y : K) : K :=
  dblSlope a x y * (x - dblX a x y) - y

/-- H2 (R1078): negation-equivariance of affine tangent-line doubling on `E_{a,b}`. -/
def H2 (K : Type*) [Field K] : Prop :=
  ∀ a x y : K, 2 * y ≠ 0 →
    dblX a x (-y) = dblX a x y ∧ dblY a x (-y) = -dblY a x y

/-- Negating `y` negates the tangent-line slope: `λ(a, x, -y) = -λ(a, x, y)`. -/
theorem dblSlope_neg {K : Type*} [Field K] (a x y : K) :
    dblSlope a x (-y) = -dblSlope a x y := by
  unfold dblSlope
  have hden : 2 * (-y) = -(2 * y) := by ring
  rw [hden, div_neg]

/-- The x-coordinate of `[2]P` is invariant under negation `P ↦ -P`. -/
theorem dblX_neg {K : Type*} [Field K] (a x y : K) :
    dblX a x (-y) = dblX a x y := by
  unfold dblX
  rw [dblSlope_neg, neg_sq]

/-- The y-coordinate of `[2]P` is negated under negation `P ↦ -P`. -/
theorem dblY_neg {K : Type*} [Field K] (a x y : K) :
    dblY a x (-y) = -dblY a x y := by
  unfold dblY
  rw [dblSlope_neg, dblX_neg]
  ring

/-- **Target reduction contract `R1078.H2`**: for any field `K` and `a, x, y : K` with
    `2 * y ≠ 0`, `dblX a x (-y) = dblX a x y` and `dblY a x (-y) = -dblY a x y`. -/
theorem h2_proof {K : Type*} [Field K] : R1078.H2 K := by
  intro a x y hy
  have hden : 2 * (-y) ≠ 0 := by
    intro h
    apply hy
    linear_combination -h
  have hlam : dblSlope a x y * (2 * y) = 3 * x ^ 2 + a := by
    unfold dblSlope
    exact div_mul_cancel₀ _ hy
  have hlam_neg : dblSlope a x (-y) * (2 * (-y)) = 3 * x ^ 2 + a := by
    unfold dblSlope
    exact div_mul_cancel₀ _ hden
  have hslope : dblSlope a x (-y) = -dblSlope a x y := by
    apply mul_right_cancel₀ hy
    linear_combination -hlam_neg + hlam
  have hx : dblX a x (-y) = dblX a x y := by
    unfold dblX
    rw [hslope]
    ring
  have hy_out : dblY a x (-y) = -dblY a x y := by
    unfold dblY
    rw [hslope, hx]
    ring
  exact ⟨hx, hy_out⟩

/-- Curve membership is preserved by negation: `(x, y) ∈ E_{a,b} → (x, -y) ∈ E_{a,b}`. -/
theorem onWeier_neg {K : Type*} [Field K] {a b x y : K} (hon : OnWeier a b x y) :
    OnWeier a b x (-y) := by
  unfold OnWeier at hon ⊢
  linear_combination hon

/-- Combined curve closure and negation equivariance: doubling `-P` stays on `E_{a,b}`. -/
theorem dbl_neg_onWeier {K : Type*} [Field K] {a b x y : K}
    (hon : OnWeier a b x y) (hy : 2 * y ≠ 0) :
    OnWeier a b (dblX a x (-y)) (dblY a x (-y)) := by
  have hlam : dblSlope a x y * (2 * y) = 3 * x ^ 2 + a := by
    unfold dblSlope
    exact div_mul_cancel₀ _ hy
  set lam := dblSlope a x y
  have ha : a = 2 * lam * y - 3 * x ^ 2 := by
    linear_combination -hlam
  have hb : b = y ^ 2 - x ^ 3 - a * x := by
    unfold OnWeier at hon
    linear_combination -hon
  rw [dblX_neg, dblY_neg]
  change (- (lam * (x - (lam ^ 2 - 2 * x)) - y)) ^ 2 =
    (lam ^ 2 - 2 * x) ^ 3 + a * (lam ^ 2 - 2 * x) + b
  rw [hb, ha]
  ring

/-- 4-torsion characterization: when `2 ≠ 0`, `[2](-P) = [2]P` iff `dblY a x y = 0`
    (i.e. `[2]P` is a 2-torsion point). -/
theorem dblY_neg_eq_self_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a x y : K) :
    dblY a x (-y) = dblY a x y ↔ dblY a x y = 0 := by
  rw [dblY_neg]
  constructor
  · intro h
    have h0 : (2 : K) * dblY a x y = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h0).resolve_left h2
  · intro h
    rw [h, neg_zero]

/-- Weighted isomorphism scaling equivariance: under `(a, x, y) ↦ (u^4 a, u^2 x, u^3 y)`
    for `u ≠ 0`, `dblSlope` scales by `u`, `dblX` by `u^2`, and `dblY` by `u^3`. -/
theorem dbl_scale_equiv {K : Type*} [Field K] {u : K} (hu : u ≠ 0) (a x y : K) :
    dblSlope (u ^ 4 * a) (u ^ 2 * x) (u ^ 3 * y) = u * dblSlope a x y ∧
    dblX (u ^ 4 * a) (u ^ 2 * x) (u ^ 3 * y) = u ^ 2 * dblX a x y ∧
    dblY (u ^ 4 * a) (u ^ 2 * x) (u ^ 3 * y) = u ^ 3 * dblY a x y := by
  have hs : dblSlope (u ^ 4 * a) (u ^ 2 * x) (u ^ 3 * y) = u * dblSlope a x y := by
    unfold dblSlope
    field_simp [hu]
  have hx : dblX (u ^ 4 * a) (u ^ 2 * x) (u ^ 3 * y) = u ^ 2 * dblX a x y := by
    unfold dblX
    rw [hs]
    ring
  have hy : dblY (u ^ 4 * a) (u ^ 2 * x) (u ^ 3 * y) = u ^ 3 * dblY a x y := by
    unfold dblY
    rw [hs, hx]
    ring
  exact ⟨hs, hx, hy⟩

/-- Purely constructive `CommRing` companion: cleared-denominator tangent doubling
    satisfies negation equivariance over any commutative ring (no field inverses). -/
theorem dbl_commRing_neg_equiv {R : Type*} [CommRing R] (a x y lam : R)
    (hlam : lam * (2 * y) = 3 * x ^ 2 + a) :
    (-lam) * (2 * (-y)) = 3 * x ^ 2 + a ∧
    ((-lam) ^ 2 - 2 * x) = (lam ^ 2 - 2 * x) ∧
    ((-lam) * (x - ((-lam) ^ 2 - 2 * x)) - (-y)) = -(lam * (x - (lam ^ 2 - 2 * x)) - y) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hlam
  · ring
  · ring

end R1078
