import Mathlib.Tactic

/-!
# Box-Cox, Yeo-Johnson, Probit Symmetry, GELU, and SiLU/Swish/Mish

Five feature-transform and neural-activation theorems:
1. Power Box-Cox transform (x^n - 1) / n vanishes at x = 1 and is strictly increasing on x > 0.
2. Quadratic Yeo-Johnson transform vanishes at 0 and is strictly increasing on all of K.
3. Odd-symmetric probit-style CDF satisfies Phi(0) = 1/2 and Phi(z) + Phi(-z) = 1.
4. Gated activation identity f(x) - f(-x) = x for GELU, SiLU, and Swish.
5. Nonnegative gating bounds 0 <= x * p <= x and zero characterization.
-/

namespace BoxCoxYeoJohnsonProbitGELUSiLU

/-- Power Box-Cox transform vanishes at 1 and strictly increases on positive inputs. -/
theorem box_cox_strict_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) (hn : 1 ≤ n) (x1 x2 : K) (hx1 : 0 < x1) (hlt : x1 < x2) :
    ((1 : K) ^ n - 1) / (n : K) = 0 ∧
      (x1 ^ n - 1) / (n : K) < (x2 ^ n - 1) / (n : K) := by
  have hnp : (0 : K) < (n : K) := Nat.cast_pos.mpr (by omega)
  have hpow : x1 ^ n < x2 ^ n := pow_lt_pow_left₀ hlt hx1.le (by omega)
  exact ⟨by simp, div_lt_div_of_pos_right (by linarith) hnp⟩

/-- Quadratic Yeo-Johnson transform is continuous at 0 and strictly increasing. -/
theorem yeo_johnson_monotone {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (y1 y2 : K) (hlt : y1 < y2) :
    let yj (y : K) := if 0 ≤ y then ((y + 1) ^ 2 - 1) / 2 else -(((1 - y) ^ 2 - 1) / 2)
    yj 0 = 0 ∧ yj y1 < yj y2 := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  split_ifs with h1 h2 h2
  · nlinarith
  · linarith
  · push_neg at h1; nlinarith
  · push_neg at h1 h2; nlinarith

/-- Symmetric probit-like CDF satisfies phi(0) = 1/2 and phi(z) + phi(-z) = 1. -/
theorem probit_half_at_zero {K : Type*} [Field K] [CharZero K]
    (phi : K → K) (hsym : ∀ z, phi (-z) = 1 - phi z) (z : K) :
    phi 0 = 1 / 2 ∧ phi z + phi (-z) = 1 := by
  have h0 : phi 0 = 1 - phi 0 := by simpa using hsym 0
  have hhalf : phi 0 = 1 / 2 := by
    have h2 : 2 * phi 0 = 1 := by linear_combination h0
    field_simp
    linear_combination h2
  exact ⟨hhalf, by linear_combination hsym z⟩

/-- Gated activation identity shared by GELU, SiLU, and Swish: f(x) - f(-x) = x. -/
theorem gelu_silu_diff_id {K : Type*} [CommRing K]
    (p : K → K) (hsym : ∀ x, p (-x) = 1 - p x) (x : K) :
    let f (u : K) := u * p u
    f 0 = 0 ∧ f x - f (-x) = x := by
  dsimp only
  exact ⟨by simp, by rw [hsym]; ring⟩

/-- Nonnegative gate 0 <= p <= 1 on x >= 0 obeys 0 <= x * p <= x. -/
theorem swish_gate_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (x p : K) (hx : 0 ≤ x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ x * p ∧ x * p ≤ x ∧ (x * p = 0 ↔ x = 0 ∨ p = 0) :=
  ⟨mul_nonneg hx hp0, by nlinarith, mul_eq_zero⟩

end BoxCoxYeoJohnsonProbitGELUSiLU
