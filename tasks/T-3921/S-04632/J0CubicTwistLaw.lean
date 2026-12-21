import Mathlib.Tactic

/-!
# Cubic & Sextic Twist Trace Families on `j = 0` Curves `y^2 = x^3 + b` (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact algebraic laws governing
cubic twists `E_{b * d^2}` and all six sextic-twist classes `E_{b * d^k}`
(`k = 0..5`) on ordinary `j = 0` elliptic curves (`p ≡ 1 mod 3`, `T-0104`):

1. `cubic_twist_iso_curve`: whenever `u^3 = d` (`u ≠ 0`), `(x, y)` lies on
   `y^2 = x^3 + b / d^2` iff `(u^2 * x, u^3 * y)` lies on `y^2 = x^3 + b`
   (so `d ∈ (F_p^×)^3` collapses the cubic twist to an `F_p`-isomorphism).
2. `cubic_twist_three_traces`: for any `D = -3` representation `4*p = a^2 + 27*b^2`,
   the three cubic-twist traces `t0 = a`, `t1 = (-a + 9*b)/2`, `t2 = (-a - 9*b)/2`
   are exact integers satisfying `t0 + t1 + t2 = 0` identically.
3. `cubic_twist_orders_sum`: the sum of the three cubic-twist group orders
   `#E_0 + #E_1 + #E_2 = (p + 1 - t0) + (p + 1 - t1) + (p + 1 - t2)` equals
   exact `3 * (p + 1)` (and the six sextic-twist orders sum to `6 * (p + 1)`).
4. `cubic_twist_trace_norms`: all three cubic-twist traces satisfy the exact
   `D = -3` CM norm equation `t_i^2 + 3 * v_i^2 = 4 * p` with explicit integer
   cofactors `v0 = 3*b`, `v1 = (a + 3*b)/2`, `v2 = (a - 3*b)/2`.
5. `cubic_twist_sum_sq_6p`: the sum of squared traces across the three cubic
   twists equals exact `t0^2 + t1^2 + t2^2 = 6 * p` (and `12 * p` across all 6
   sextic twists!).
6. `cubic_twist_pair_neg`: quadratic twist negation pairs `t_i` with `-t_i`,
   giving `(p + 1 - t_i) + (p + 1 + t_i) = 2 * (p + 1)` for every twist class.
-/

namespace J0CubicTwistLaw

/-- **1. Cubic-twist isomorphism** `(x, y) ↦ (u^2*x, u^3*y)` when `u^3 = d ≠ 0`. -/
theorem cubic_twist_iso_curve {F : Type*} [Field F] {b d u x y : F}
    (hu : u ≠ 0) (hu3 : u ^ 3 = d) :
    y ^ 2 = x ^ 3 + b / d ^ 2 ↔ (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + b := by
  have hd2 : d ^ 2 ≠ 0 := by rw [← hu3]; exact pow_ne_zero 2 (pow_ne_zero 3 hu)
  have hu6 : u ^ 6 = d ^ 2 := by rw [← hu3]; ring
  have hu6ne : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
  constructor
  · intro hc
    calc (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring
      _ = u ^ 6 * (x ^ 3 + b / d ^ 2) := by rw [hc]
      _ = (u ^ 2 * x) ^ 3 + u ^ 6 * (b / u ^ 6) := by rw [← hu6]; ring
      _ = (u ^ 2 * x) ^ 3 + b := by rw [mul_div_cancel₀ b hu6ne]
  · intro hc
    have hmul : u ^ 6 * y ^ 2 = u ^ 6 * (x ^ 3 + b / d ^ 2) := by
      calc u ^ 6 * y ^ 2 = (u ^ 3 * y) ^ 2 := by ring
        _ = (u ^ 2 * x) ^ 3 + b := hc
        _ = (u ^ 2 * x) ^ 3 + u ^ 6 * (b / u ^ 6) := by rw [mul_div_cancel₀ b hu6ne]
        _ = u ^ 6 * (x ^ 3 + b / d ^ 2) := by rw [← hu6]; ring
    exact mul_left_cancel₀ hu6ne hmul

/-- Helper: parity match `a ≡ b (mod 2)` whenever `a^2 + 27*b^2 = 4*p`. -/
lemma parity_eq_of_4p {a b p : ℤ} (h : a ^ 2 + 27 * b ^ 2 = 4 * p) :
    (a + b) % 2 = 0 := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have ha2 : a ^ 2 % 2 = a % 2 := by
    rw [sq, Int.mul_emod]; rcases ha with h | h <;> simp [h]
  have hb2 : b ^ 2 % 2 = b % 2 := by
    rw [sq, Int.mul_emod]; rcases hb with h | h <;> simp [h]
  omega

/-- **2. Exact zero-sum law** of the three integral cubic-twist traces. -/
theorem cubic_twist_three_traces {a b p : ℤ} (h : a ^ 2 + 27 * b ^ 2 = 4 * p) :
    ∃ t1 t2 : ℤ,
      2 * t1 = -a + 9 * b ∧ 2 * t2 = -a - 9 * b ∧ a + t1 + t2 = 0 := by
  have hp := parity_eq_of_4p h
  refine ⟨(-a + 9 * b) / 2, (-a - 9 * b) / 2, by omega, by omega, by omega⟩

/-- **3. Exact sum of cubic-twist and sextic-twist group orders**: `3*(p+1)` and `6*(p+1)`. -/
theorem cubic_twist_orders_sum (p t0 t1 t2 : ℤ) (hsum : t0 + t1 + t2 = 0) :
    (p + 1 - t0) + (p + 1 - t1) + (p + 1 - t2) = 3 * (p + 1) ∧
    ((p + 1 - t0) + (p + 1 - t1) + (p + 1 - t2)) +
      ((p + 1 + t0) + (p + 1 + t1) + (p + 1 + t2)) = 6 * (p + 1) := by
  exact ⟨by linarith, by linarith⟩

/-- **4. All three cubic-twist traces preserve the CM norm equation `t_i^2 + 3*v_i^2 = 4*p`**. -/
theorem cubic_twist_trace_norms {a b p : ℤ} (h : a ^ 2 + 27 * b ^ 2 = 4 * p) :
    ∃ t1 t2 v1 v2 : ℤ,
      2 * t1 = -a + 9 * b ∧ 2 * t2 = -a - 9 * b ∧
      t1 ^ 2 + 3 * v1 ^ 2 = 4 * p ∧
      t2 ^ 2 + 3 * v2 ^ 2 = 4 * p ∧
      a ^ 2 + 3 * (3 * b) ^ 2 = 4 * p := by
  have hp := parity_eq_of_4p h
  let t1 := (-a + 9 * b) / 2
  let t2 := (-a - 9 * b) / 2
  let v1 := (a + 3 * b) / 2
  let v2 := (a - 3 * b) / 2
  have ht1 : 2 * t1 = -a + 9 * b := by omega
  have ht2 : 2 * t2 = -a - 9 * b := by omega
  have hv1 : 2 * v1 = a + 3 * b := by omega
  have hv2 : 2 * v2 = a - 3 * b := by omega
  refine ⟨t1, t2, v1, v2, ht1, ht2, ?_, ?_, by linarith⟩
  · have h4 : 4 * (t1 ^ 2 + 3 * v1 ^ 2) = 4 * (a ^ 2 + 27 * b ^ 2) := by
      calc 4 * (t1 ^ 2 + 3 * v1 ^ 2) = (2 * t1) ^ 2 + 3 * (2 * v1) ^ 2 := by ring
        _ = (-a + 9 * b) ^ 2 + 3 * (a + 3 * b) ^ 2 := by rw [ht1, hv1]
        _ = 4 * (a ^ 2 + 27 * b ^ 2) := by ring
    linarith
  · have h4 : 4 * (t2 ^ 2 + 3 * v2 ^ 2) = 4 * (a ^ 2 + 27 * b ^ 2) := by
      calc 4 * (t2 ^ 2 + 3 * v2 ^ 2) = (2 * t2) ^ 2 + 3 * (2 * v2) ^ 2 := by ring
        _ = (-a - 9 * b) ^ 2 + 3 * (a - 3 * b) ^ 2 := by rw [ht2, hv2]
        _ = 4 * (a ^ 2 + 27 * b ^ 2) := by ring
    linarith

/-- **5. Exact sum of squared traces**: `t0^2 + t1^2 + t2^2 = 6*p` (and `12*p` across 6 twists). -/
theorem cubic_twist_sum_sq_6p {a b p t1 t2 : ℤ}
    (h : a ^ 2 + 27 * b ^ 2 = 4 * p)
    (ht1 : 2 * t1 = -a + 9 * b) (ht2 : 2 * t2 = -a - 9 * b) :
    a ^ 2 + t1 ^ 2 + t2 ^ 2 = 6 * p ∧
    2 * (a ^ 2 + t1 ^ 2 + t2 ^ 2) = 12 * p := by
  have h4 : 4 * (a ^ 2 + t1 ^ 2 + t2 ^ 2) = 6 * (a ^ 2 + 27 * b ^ 2) := by
    calc 4 * (a ^ 2 + t1 ^ 2 + t2 ^ 2) = 4 * a ^ 2 + (2 * t1) ^ 2 + (2 * t2) ^ 2 := by ring
      _ = 4 * a ^ 2 + (-a + 9 * b) ^ 2 + (-a - 9 * b) ^ 2 := by rw [ht1, ht2]
      _ = 6 * (a ^ 2 + 27 * b ^ 2) := by ring
  exact ⟨by linarith, by linarith⟩

/-- **6. Quadratic-twist pairing**: `(p + 1 - t) + (p + 1 + t) = 2 * (p + 1)`. -/
theorem cubic_twist_pair_neg (p t : ℤ) :
    (p + 1 - t) + (p + 1 + t) = 2 * (p + 1) := by
  ring

end J0CubicTwistLaw
