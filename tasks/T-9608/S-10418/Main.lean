import Mathlib

namespace R1078

/-- Point `(x, y)` lies on the short Weierstrass curve `y^2 = x^3 + a*x + b`. -/
def OnWeier {K : Type*} [Field K] (a b x y : K) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Tangent-line slope at `(x, y)`. -/
def dblSlope {K : Type*} [Field K] (a x y : K) : K :=
  (3 * x ^ 2 + a) / (2 * y)

/-- x-coordinate of the doubled point. -/
def dblX {K : Type*} [Field K] (a x y : K) : K :=
  dblSlope a x y ^ 2 - 2 * x

/-- y-coordinate of the doubled point. -/
def dblY {K : Type*} [Field K] (a x y : K) : K :=
  dblSlope a x y * (x - dblX a x y) - y

/-- H1 (R1078): affine tangent-line doubling preserves the curve. -/
def H1 (K : Type*) [Field K] : Prop :=
  ∀ a b x y : K, OnWeier a b x y → 2 * y ≠ 0 →
    OnWeier a b (dblX a x y) (dblY a x y)

theorem h1_proof {K : Type*} [Field K] : R1078.H1 K := by
  intro a b x y hon hy
  -- The slope relation, cleared of its denominator.
  have hlam : dblSlope a x y * (2 * y) = 3 * x ^ 2 + a := by
    unfold dblSlope
    exact div_mul_cancel₀ _ hy
  set lam := dblSlope a x y with hlamdef
  -- Express `a` through the slope and `b` through the curve equation;
  -- the goal then becomes a polynomial identity in the slope, x and y.
  have ha : a = 2 * lam * y - 3 * x ^ 2 := by
    linear_combination -hlam
  have hb : b = y ^ 2 - x ^ 3 - a * x := by
    unfold OnWeier at hon
    linear_combination -hon
  show OnWeier a b (lam ^ 2 - 2 * x) (lam * (x - (lam ^ 2 - 2 * x)) - y)
  unfold OnWeier
  rw [hb, ha]
  ring

end R1078
