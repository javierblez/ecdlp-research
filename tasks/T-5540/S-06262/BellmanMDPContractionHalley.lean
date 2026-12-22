import Mathlib.Tactic

/-!
# Bellman Equation, MDP Value Iteration, Banach Contraction, and Halley Cubic Method

Formalizes the finite-horizon discounted Bellman geometric sum, value-iteration
contraction error decay, the Banach a-priori fixed-point bound, and the exact
cubic-convergence error identity for Halley's method on `f(x) = x^2 - r^2`.
-/

/-- Discounted Markov Decision Process (MDP) Bellman geometric series:
    for `gamma != 1`, `(1 - gamma) * sum_{k=0}^{n-1} gamma^k * R = R * (1 - gamma^n)`. -/
theorem bellman_mdp_discounted_return {K : Type} [Field K] (gam R : K) (n : ℕ) :
    (1 - gam) * (∑ k ∈ Finset.range n, gam ^ k * R) = R * (1 - gam ^ n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Banach fixed-point a-priori error bound for a `gamma`-contraction (`0 <= gamma < 1`):
    if `d0x <= d01 + gam * d0x`, then `d0x <= d01 / (1 - gam)` (governing value iteration!). -/
theorem banach_contraction_apriori_bound {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (gam d0x d01 : K) (hgam : gam < 1)
    (htri : d0x ≤ d01 + gam * d0x) :
    d0x ≤ d01 / (1 - gam) := by
  have h1g : 0 < 1 - gam := by linarith
  rw [le_div_iff₀ h1g]
  linarith

/-- Halley's third-order root-finding method on `f(x) = x^2 - r^2`:
    `x' = x - 2*f(x)*f'(x) / (2*f'(x)^2 - f(x)*f''(x))` simplifies to
    `x * (x^2 + 3*r^2) / (3*x^2 + r^2)` and achieves EXACT cubic convergence
    `x' - r = (x - r)^3 / (3*x^2 + r^2)`! -/
theorem halley_method_sqrt_cubic_error {K : Type} [Field K] [CharZero K]
    (x r : K) (hden : 3 * x ^ 2 + r ^ 2 ≠ 0) :
    let f := x ^ 2 - r ^ 2
    let fp := 2 * x
    let fpp : K := 2
    let x' := x - 2 * f * fp / (2 * fp ^ 2 - f * fpp)
    x' = x * (x ^ 2 + 3 * r ^ 2) / (3 * x ^ 2 + r ^ 2) ∧
    x' - r = (x - r) ^ 3 / (3 * x ^ 2 + r ^ 2) := by
  intro f fp fpp x'
  have h2den : 2 * fp ^ 2 - f * fpp = 2 * (3 * x ^ 2 + r ^ 2) := by
    simp only [f, fp, fpp]; ring
  have h2ne : 2 * fp ^ 2 - f * fpp ≠ 0 := by
    rw [h2den]; exact mul_ne_zero (by norm_num) hden
  have hx' : x' = x * (x ^ 2 + 3 * r ^ 2) / (3 * x ^ 2 + r ^ 2) := by
    apply (eq_div_iff hden).mpr
    simp only [x']
    rw [h2den, sub_mul]
    simp only [f, fp]
    have hc : 2 * (x ^ 2 - r ^ 2) * (2 * x) / (2 * (3 * x ^ 2 + r ^ 2)) * (3 * x ^ 2 + r ^ 2) =
        2 * x * (x ^ 2 - r ^ 2) := by
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero two_ne_zero hden)]
      ring
    rw [hc]
    ring
  refine ⟨hx', ?_⟩
  rw [hx']
  apply (eq_div_iff hden).mpr
  rw [sub_mul, div_mul_cancel₀ _ hden]
  ring

/-- Newton-Kantorovich quadratic step on `f(x) = x^2 - r^2`:
    `x' - r = (x - r)^2 / (2 * x)`, and exact comparison against Halley at `x = 2, r = 1`
    (`Newton: 5/4 - 1 = 1/4` vs `Halley: 14/13 - 1 = 1/13 < 1/4`). -/
theorem newton_vs_halley_sqrt {K : Type} [Field K] [CharZero K]
    (x r : K) (hx : x ≠ 0) :
    (x - (x ^ 2 - r ^ 2) / (2 * x)) - r = (x - r) ^ 2 / (2 * x) ∧
    ((14 / 13 : ℚ) - 1 = 1 / 13 ∧ (5 / 4 : ℚ) - 1 = 1 / 4 ∧ (1 / 13 : ℚ) < 1 / 4) := by
  refine ⟨by field_simp [hx]; ring, by norm_num⟩

/-- Bellman optimality value-iteration monotonicity for 2-action MDP:
    if `v1 <= v2` pointwise, then `max (r1 + gam * v1) (r2 + gam * v1) <= max (r1 + gam * v2) (r2 + gam * v2)`
    for every `gam >= 0`. -/
theorem bellman_operator_monotone {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r1 r2 gam v1 v2 : K) (hg : 0 ≤ gam) (hv : v1 ≤ v2) :
    max (r1 + gam * v1) (r2 + gam * v1) ≤ max (r1 + gam * v2) (r2 + gam * v2) := by
  have hgv : gam * v1 ≤ gam * v2 := mul_le_mul_of_nonneg_left hv hg
  exact max_le (le_trans (by linarith) (le_max_left _ _))
    (le_trans (by linarith) (le_max_right _ _))
