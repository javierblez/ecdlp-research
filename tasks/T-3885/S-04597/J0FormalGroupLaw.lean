import Mathlib.Tactic

/-!
# Formal Group Law of `j = 0` Elliptic Curves `E_b : y^2 = x^3 + b` near Infinity (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact local-parameter formal
group equation `w = z^3 + b * w^3` (`z = -x/y`, `w = -1/y`) of `j = 0` curves
`E_b : y^2 = x^3 + b` (`T-0104`):

1. `j0_fg_equation`: dividing `y^2 = x^3 + b` by `-y^3` yields the exact
   formal-group curve equation **`w = z^3 + b * w^3`** (zero `a_1, a_2, a_3, a_4`
   terms, pure cubic fixed-point equation!).
2. `j0_fg_phi_equivariance`: under the CM automorphism `φ(x, y) = (ω*x, y)`
   (`ω^2 + ω + 1 = 0`), `z(φP) = ω * z(P)` while **`w(φP) = w(P)`** (invariant!).
3. `j0_fg_neg_odd`: under `-(x, y) = (x, -y)`, `z(-P) = -z(P)` and `w(-P) = -w(P)`.
4. `j0_fg_picard_step2`: exact Picard iteration `w_2 = z^3 + b * (z^3)^3 = z^3 + b * z^9`
   satisfies `w_2 - (z^3 + b * w_2^3) = -b^2 * z^{15} * (3 + 3*b*z^6 + b^2*z^{12})`
   (exact divisibility by `z^{15}`!).
5. `j0_fg_picard_step3`: exact 3-term truncation `w_3 = z^3 + b*z^9 + 3*b^2*z^{15}`
   satisfies `z^{21} ∣ (w_3 - (z^3 + b * w_3^3))` (Fuss-Catalan coefficients `1, 1, 3`!).
6. `j0_fg_picard_step4`: exact 4-term truncation
   `w_4 = z^3 + b*z^9 + 3*b^2*z^{15} + 12*b^3*z^{21}` satisfies
   `z^{27} ∣ (w_4 - (z^3 + b * w_4^3))` (Fuss-Catalan coefficients `1, 1, 3, 12`!),
   plus `G_6` equivariance of `w_4(ω*z) = w_4(z)` and `w_4(-z) = -w_4(z)`!
-/

namespace J0FormalGroupLaw

/-- Exact 4-term formal-group truncation `w_4(b, z) = z^3 + b*z^9 + 3*b^2*z^{15} + 12*b^3*z^{21}`. -/
def w4 {R : Type*} [CommRing R] (b z : R) : R :=
  z ^ 3 + b * z ^ 9 + 3 * b ^ 2 * z ^ 15 + 12 * b ^ 3 * z ^ 21

/-- **1. Exact local-parameter curve equation** `w = z^3 + b * w^3` at infinity. -/
theorem j0_fg_equation {F : Type*} [Field F] {b x y : F}
    (hy : y ≠ 0) (hc : y ^ 2 = x ^ 3 + b) :
    let z := -x / y
    let w := -1 / y
    w = z ^ 3 + b * w ^ 3 := by
  dsimp only
  have hy3 : y ^ 3 ≠ 0 := pow_ne_zero 3 hy
  rw [div_pow, div_pow, ← mul_div_assoc, ← add_div, div_eq_div_iff hy hy3]
  calc -1 * y ^ 3 = -y * y ^ 2 := by ring
    _ = -y * (x ^ 3 + b) := by rw [hc]
    _ = ((-x) ^ 3 + b * (-1) ^ 3) * y := by ring

/-- **2. Exact `φ`-equivariance** `z(φP) = ω*z(P)`, `w(φP) = w(P)`. -/
theorem j0_fg_phi_equivariance {F : Type*} [Field F] (ω x y : F) :
    -(ω * x) / y = ω * (-x / y) ∧ (-1 : F) / y = -1 / y := by
  exact ⟨by ring, rfl⟩

/-- **3. Exact oddness under point negation**: `z(-P) = -z(P)` and `w(-P) = -w(P)`. -/
theorem j0_fg_neg_odd {F : Type*} [Field F] (x y : F) :
    -x / (-y) = -(-x / y) ∧ (-1 : F) / (-y) = -(-1 / y) := by
  exact ⟨by rw [div_neg], by rw [div_neg]⟩

/-- **4. Exact order-15 residual** for `w_2 = z^3 + b * z^9`. -/
theorem j0_fg_picard_step2 {R : Type*} [CommRing R] (b z : R) :
    let w2 := z ^ 3 + b * z ^ 9
    z ^ 15 ∣ (w2 - (z ^ 3 + b * w2 ^ 3)) :=
  ⟨-(3 * b ^ 2 + 3 * b ^ 3 * z ^ 6 + b ^ 4 * z ^ 12), by ring⟩

/-- **5. Exact order-21 residual** for `w_3 = z^3 + b*z^9 + 3*b^2*z^{15}`. -/
theorem j0_fg_picard_step3 {R : Type*} [CommRing R] (b z : R) :
    let w3 := z ^ 3 + b * z ^ 9 + 3 * b ^ 2 * z ^ 15
    z ^ 21 ∣ (w3 - (z ^ 3 + b * w3 ^ 3)) :=
  ⟨-(12 * b ^ 3 + 19 * b ^ 4 * z ^ 6 + 36 * b ^ 5 * z ^ 12 +
     27 * b ^ 6 * z ^ 18 + 27 * b ^ 7 * z ^ 24), by ring⟩

/-- **6. Exact order-27 residual** for `w_4 = z^3 + b*z^9 + 3*b^2*z^{15} + 12*b^3*z^{21}`
AND exact `G_6` symmetry `w_4(ω*z) = w_4(z)`, `w_4(-z) = -w_4(z)`! -/
theorem j0_fg_picard_step4_and_g6 {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (b z : R) :
    z ^ 27 ∣ (w4 b z - (z ^ 3 + b * (w4 b z) ^ 3)) ∧
    w4 b (ω * z) = w4 b z ∧
    w4 b (-z) = -w4 b z := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨-(55 * b ^ 4 + 108 * b ^ 5 * z ^ 6 + 279 * b ^ 6 * z ^ 12 +
              675 * b ^ 7 * z ^ 18 + 756 * b ^ 8 * z ^ 24 +
              1296 * b ^ 9 * z ^ 30 + 1728 * b ^ 10 * z ^ 36), ?_⟩
    unfold w4; ring
  · unfold w4
    have hpow : ∀ k : ℕ, (ω * z) ^ (3 * k) = z ^ (3 * k) := fun k => by
      rw [mul_pow, pow_mul, hω3, one_pow, one_mul]
    rw [show (3 : ℕ) = 3 * 1 by rfl, hpow 1,
        show (9 : ℕ) = 3 * 3 by rfl, hpow 3,
        show (15 : ℕ) = 3 * 5 by rfl, hpow 5,
        show (21 : ℕ) = 3 * 7 by rfl, hpow 7]
  · unfold w4; ring

end J0FormalGroupLaw
