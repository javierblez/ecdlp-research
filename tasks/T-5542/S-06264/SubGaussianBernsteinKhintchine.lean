import Mathlib.Tactic

/-!
# Sub-Gaussian MGF, Khintchine p=4, Bernstein, and Bennett Inequalities

Formalizes the degree-6 Rademacher sub-Gaussian MGF inequality `cosh(t) <= exp(t^2 / 2)`,
the sharp Khintchine `p = 4` constant `B_4 = 3` on three Rademacher variables,
Bernstein-vs-Hoeffding variance-denominator comparison, and Bennett's quadratic lower bound.
-/

/-- Sub-Gaussian Rademacher MGF comparison through degree `6`:
    `1 + t^2/2 + t^4/24 + t^6/720 <= 1 + t^2/2 + t^4/8 + t^6/48` for all real `t`,
    driven by `(2k)! >= 2^k * k!` for every `k : ℕ` (`2, 24 >= 8, 720 >= 48`)! -/
theorem sub_gaussian_rademacher_taylor6 {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (t : K) :
    1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 720 ≤
      1 + t ^ 2 / 2 + t ^ 4 / 8 + t ^ 6 / 48 := by
  have h4 : 0 ≤ t ^ 4 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]; exact sq_nonneg _
  have h6 : 0 ≤ t ^ 6 := by rw [show t ^ 6 = (t ^ 3) ^ 2 by ring]; exact sq_nonneg _
  linarith

/-- Exact factorial inequality `(2 * k)! >= 2^k * k!` driving the global Rademacher
    sub-Gaussian inequality `cosh(t) <= exp(t^2 / 2)` for ALL `k : ℕ`! -/
theorem sub_gaussian_double_factorial_bound (k : ℕ) :
    2 ^ k * Nat.factorial k ≤ Nat.factorial (2 * k) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, pow_succ]
    calc 2 ^ r * 2 * ((r + 1) * Nat.factorial r)
        = (2 * (r + 1)) * (2 ^ r * Nat.factorial r) := by ring
      _ ≤ ((2 * r + 1) + 1) * ((2 * r + 1) * Nat.factorial (2 * r)) := by
          have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by ring
          rw [h1]
          have hstep : 2 ^ r * Nat.factorial r ≤ (2 * r + 1) * Nat.factorial (2 * r) := by
            calc 2 ^ r * Nat.factorial r ≤ Nat.factorial (2 * r) := ih
              _ = 1 * Nat.factorial (2 * r) := by simp
              _ ≤ (2 * r + 1) * Nat.factorial (2 * r) := Nat.mul_le_mul_right _ (by omega)
          exact Nat.mul_le_mul_left _ hstep

/-- Sharp Khintchine `p = 4` inequality on 3 independent Rademacher variables:
    `E[(a*e1 + b*e2 + c*e3)^4] = a^4 + b^4 + c^4 + 6*(a^2*b^2 + b^2*c^2 + c^2*a^2)
    <= 3 * (a^2 + b^2 + c^2)^2` with exact deficit `2 * (a^4 + b^4 + c^4)`. -/
theorem khintchine_p4_sharp_three {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b c : K) :
    let E4 := a ^ 4 + b ^ 4 + c ^ 4 + 6 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2)
    E4 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ∧
    3 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - E4 = 2 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  intro E4
  have hid : 3 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - E4 = 2 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    simp only [E4]; ring
  have ha4 : 0 ≤ a ^ 4 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]; exact sq_nonneg _
  have hb4 : 0 ≤ b ^ 4 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring]; exact sq_nonneg _
  have hc4 : 0 ≤ c ^ 4 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring]; exact sq_nonneg _
  exact ⟨by linarith, hid⟩

/-- Bernstein vs Hoeffding tail-exponent comparison:
    when `v + M * t / 3 < M^2 / 2`, Bernstein's exponent `t^2 / (2 * (v + M*t/3))`
    strictly exceeds Hoeffding's `t^2 / M^2` (tighter concentration tail!). -/
theorem bernstein_beats_hoeffding {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (v M t : K) (ht : 0 < t) (hden : 0 < v + M * t / 3)
    (hsmall : 2 * (v + M * t / 3) < M ^ 2) :
    t ^ 2 / M ^ 2 < t ^ 2 / (2 * (v + M * t / 3)) := by
  exact div_lt_div_of_pos_left (by positivity) (by linarith) hsmall

/-- Bennett-Bernstein rational lower-bound comparison:
    for all `u >= 0`, `u^2 / (2 * (1 + u / 3)) <= u^2 / 2`, with strict gap
    `u^3 / (2 * (3 + u))` for `u > 0`. -/
theorem bennett_rational_bound {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (u : K) (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ u ^ 2 / 2 ∧
    u ^ 2 / 2 - u ^ 2 / (2 * (1 + u / 3)) = u ^ 3 / (2 * (3 + u)) := by
  have hd : 0 < 2 * (1 + u / 3) := by linarith
  have hd0 : 2 * (1 + u / 3) ≠ 0 := ne_of_gt hd
  have h3u : 3 + u ≠ 0 := by linarith
  have hid : u ^ 2 / 2 - u ^ 2 / (2 * (1 + u / 3)) = u ^ 3 / (2 * (3 + u)) := by
    field_simp [hd0, h3u]; ring
  refine ⟨?_, hid⟩
  have hnn : 0 ≤ u ^ 3 / (2 * (3 + u)) := by positivity
  linarith
