import Mathlib

namespace ECDLP.DualVelu3

/-- Forward degree-3 Velu isogeny x-map `E_b -> E_{-27b}` for `E_b : y^2 = x^3 + b`. -/
def psiX {K : Type*} [Field K] (b x : K) : K :=
  (x ^ 3 + 4 * b) / x ^ 2

/-- Dual degree-3 isogeny x-map `E_{-27b} -> E_b`. -/
def dualPsiX {K : Type*} [Field K] (b X : K) : K :=
  (X ^ 3 - 108 * b) / (9 * X ^ 2)

/-- Dual degree-3 isogeny y-map `E_{-27b} -> E_b`. -/
def dualPsiY {K : Type*} [Field K] (b X Y : K) : K :=
  Y * (X ^ 3 + 216 * b) / (27 * X ^ 3)

/-- The `[3]`-multiplication x-coordinate on `E_b : y^2 = x^3 + b`. -/
def xThree {K : Type*} [Field K] (b x : K) : K :=
  (x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3)
    / (9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2)

/-- Dual isogeny curve soundness: points on `E_{-27b}` map to points on `E_b`. -/
theorem dual_soundness {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    (b X Y : K) (hY : Y ^ 2 = X ^ 3 - 27 * b) (hX : X ≠ 0) :
    (dualPsiY b X Y) ^ 2 = (dualPsiX b X) ^ 3 + b := by
  have h9 : (9 : K) ≠ 0 := by
    intro h
    apply h3
    have : (3 : K) * 3 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).elim id id
  have h27 : (27 : K) ≠ 0 := by
    intro h
    apply h9
    have : (9 : K) * 3 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).elim id (fun h3' => absurd h3' h3)
  have hY2 : (dualPsiY b X Y) ^ 2
      = (X ^ 3 - 27 * b) * (X ^ 3 + 216 * b) ^ 2 / (27 * X ^ 3) ^ 2 := by
    unfold dualPsiY
    rw [div_pow, mul_pow, hY]
  rw [hY2]
  unfold dualPsiX
  field_simp
  ring

/-- Exact `[3]`-multiplication composition: dual after forward equals `[3]`. -/
theorem dual_comp_psi {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    (b x : K) (hx : x ≠ 0) (h4 : x ^ 3 + 4 * b ≠ 0) :
    dualPsiX b (psiX b x) = xThree b x := by
  unfold psiX dualPsiX xThree
  have h9 : (9 : K) ≠ 0 := by
    intro h
    apply h3
    have : (3 : K) * 3 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).elim id id
  field_simp
  ring

/-- Division-polynomial form of the `[3]`-multiplication x-coordinate. -/
theorem xThree_division {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    (b x : K) (hx : x ≠ 0) (h4 : x ^ 3 + 4 * b ≠ 0) :
    xThree b x
      = x - 4 * (x ^ 3 + b) * (2 * x ^ 6 + 40 * b * x ^ 3 - 16 * b ^ 2)
          / (3 * x * (x ^ 3 + 4 * b)) ^ 2 := by
  unfold xThree
  have h9 : (9 : K) ≠ 0 := by
    intro h
    apply h3
    have : (3 : K) * 3 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).elim id id
  have hd1 : (3 : K) * x * (x ^ 3 + 4 * b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h3 hx) h4
  have hd2 : (9 : K) * x ^ 2 * (x ^ 3 + 4 * b) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h9 (pow_ne_zero 2 hx)) (pow_ne_zero 2 h4)
  rw [div_eq_iff hd2, sub_mul]
  have hD : (3 * x * (x ^ 3 + 4 * b)) ^ 2 = 9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2 := by
    ring
  rw [hD, div_mul_cancel₀ _ hd2]
  ring

end ECDLP.DualVelu3
