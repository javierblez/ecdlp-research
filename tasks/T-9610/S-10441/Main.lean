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

/-- The 3-division polynomial `psi_3(a, b, x) = 3*x^4 + 6*a*x^2 + 12*b*x - a^2`. -/
def psi3 {K : Type*} [Field K] (a b x : K) : K :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- H3 (R1078): the exact doubling-shift identity
    `x(2P) - x(P) = -psi_3(x) / (4*y^2)`. -/
def H3 (K : Type*) [Field K] : Prop :=
  ∀ a b x y : K, OnWeier a b x y → 2 * y ≠ 0 →
    dblX a x y - x = -psi3 a b x / (4 * y ^ 2)

theorem h3_proof {K : Type*} [Field K] : R1078.H3 K := by
  intro a b x y hon hy
  have hy0 : y ≠ 0 := by
    intro hy0'
    apply hy
    simp [hy0']
  -- `2*y ≠ 0` forces `2 ≠ 0`, hence `4 ≠ 0` (characteristic not 2).
  have h2 : (2 : K) ≠ 0 := by
    intro h2
    apply hy
    rw [h2, zero_mul]
  have h4' : (4 : K) ≠ 0 := by
    have h4eq : (4 : K) = (2 : K) * 2 := by ring
    rw [h4eq]
    exact mul_ne_zero h2 h2
  have h4 : (4 : K) * y ^ 2 ≠ 0 :=
    mul_ne_zero h4' (pow_ne_zero 2 hy0)
  have hlam : dblSlope a x y * (2 * y) = 3 * x ^ 2 + a := by
    unfold dblSlope
    exact div_mul_cancel₀ _ hy
  set lam := dblSlope a x y with hlamdef
  have ha : a = 2 * lam * y - 3 * x ^ 2 := by
    linear_combination -hlam
  have hb : b = y ^ 2 - x ^ 3 - a * x := by
    unfold OnWeier at hon
    linear_combination -hon
  have hdblX : dblX a x y = lam ^ 2 - 2 * x := by
    unfold dblX
    rw [← hlamdef]
  rw [hdblX]
  unfold psi3
  rw [hb, ha]
  rw [eq_div_iff h4]
  ring

end R1078