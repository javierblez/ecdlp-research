import Mathlib

/-!
# Bernstein's Constructive Polynomial Approximation Theorem (1912) & Popoviciu's Quantitative Rate (1935)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `bernstein_moment_zero`, `bernstein_moment_one`, `bernstein_moment_falling`, & `bernstein_variance`:
   Exact binomial moment identities for the Bernstein basis `B_{n,k}(x) = C(n,k) x^k (1-x)^{n-k}`:
   - `∑_{k=0}^n B_{n,k}(x) = 1`
   - `∑_{k=0}^n k B_{n,k}(x) = n x`
   - `∑_{k=0}^n k(k-1) B_{n,k}(x) = n(n-1) x^2`
   - `∑_{k=0}^n (k/n - x)^2 B_{n,k}(x) = x(1 - x) / n ≤ 1 / (4n)` for all `x ∈ [0, 1]`, `n ≥ 1`.
2. `popoviciu_bernstein_bound`: **Popoviciu's Quantitative Rate (1935)** — for any `f : ℝ → ℝ`
   with modulus bound `ω ≥ 0` at scale `δ > 0` on `[0, 1]`, every `n ≥ 1` and `x ∈ [0, 1]` satisfy:
   `|B_n(f)(x) - f(x)| ≤ ω * (1 + x * (1 - x) / (n * δ^2)) ≤ ω * (1 + 1 / (4 * n * δ^2))`;
   in particular at `δ = 1 / √n`, `|B_n(f)(x) - f(x)| ≤ (5 / 4) * ω`!
3. `bernstein_weierstrass_uniform`: **Bernstein's Constructive Weierstrass Approximation Theorem (1912)** —
   for every `f : ℝ → ℝ` continuous on `[0, 1]` and every `ε > 0`, there exists `N : ℕ` such that
   for ALL `n ≥ N` and ALL `x ∈ [0, 1]`, the explicit polynomial `bernsteinPolynomial f n : ℝ[X]`
   satisfies `|(bernsteinPolynomial f n).eval x - f x| < ε`.
-/

namespace BernsteinPopoviciu

open Finset Polynomial

/-- Bernstein basis function `B_{n,k}(x) = C(n,k) * x^k * (1 - x)^(n - k)`. -/
def bernsteinBasis (n k : ℕ) (x : ℝ) : ℝ :=
  (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)

/-- Explicit Bernstein polynomial `B_n(f) ∈ ℝ[X]`. -/
noncomputable def bernsteinPolynomial (f : ℝ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (f ((k : ℝ) / (n : ℝ)) * (Nat.choose n k : ℝ)) *
      Polynomial.X ^ k * (1 - Polynomial.X) ^ (n - k)

lemma bernsteinPolynomial_eval (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (bernsteinPolynomial f n).eval x =
      ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / (n : ℝ)) * bernsteinBasis n k x := by
  unfold bernsteinPolynomial bernsteinBasis
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  ring

lemma bernsteinBasis_nonneg {n k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ bernsteinBasis n k x := by
  unfold bernsteinBasis
  have h1 : 0 ≤ (Nat.choose n k : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ x ^ k := pow_nonneg hx0 k
  have h3 : 0 ≤ (1 - x) ^ (n - k) := pow_nonneg (by linarith) (n - k)
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- **0th Bernstein Moment (Partition of Unity)**: `∑_{k=0}^n B_{n,k}(x) = 1`. -/
theorem bernstein_moment_zero (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), bernsteinBasis n k x = 1 := by
  unfold bernsteinBasis
  have h := add_pow x (1 - x) n
  have h1 : x + (1 - x) = 1 := by ring
  rw [h1, one_pow] at h
  exact (Finset.sum_congr rfl fun k _ => by ring).trans h.symm

private lemma choose_absorb (m k : ℕ) :
    (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k' =>
      have h0 : Nat.choose 1 (k' + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h1 : Nat.choose 0 (k' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0, h1]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have h1 := ih k'
      have h2 := ih (k' + 1)
      rw [Nat.choose_succ_succ (m + 1) (k' + 1)]
      have hr : (m + 1).choose (k' + 1) = m.choose k' + m.choose (k' + 1) :=
        Nat.choose_succ_succ m k'
      nlinarith

/-- **1st Bernstein Moment**: `∑_{k=0}^n k * B_{n,k}(x) = n * x`. -/
theorem bernstein_moment_one (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * bernsteinBasis n k x = (n : ℝ) * x := by
  cases n with
  | zero => simp [bernsteinBasis]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((k + 1 : ℕ) : ℝ) * bernsteinBasis (m + 1) (k + 1) x =
          ((m + 1 : ℕ) : ℝ) * x * bernsteinBasis m k x := by
      intro k _
      unfold bernsteinBasis
      have hch : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k :=
        choose_absorb m k
      have hchR : ((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by exact_mod_cast hch
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub, pow_succ]
      calc
        ((k + 1 : ℕ) : ℝ) * ((Nat.choose (m + 1) (k + 1) : ℝ) * (x ^ k * x) * (1 - x) ^ (m - k))
            = (((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ)) * (x ^ k * x * (1 - x) ^ (m - k)) := by ring
        _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) * (x ^ k * x * (1 - x) ^ (m - k)) := by rw [hchR]
        _ = ((m + 1 : ℕ) : ℝ) * x * ((Nat.choose m k : ℝ) * x ^ k * (1 - x) ^ (m - k)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, bernstein_moment_zero m x, mul_one]

/-- **2nd Falling Bernstein Moment**: `∑_{k=0}^n k*(k-1) * B_{n,k}(x) = n*(n-1) * x^2`. -/
theorem bernstein_moment_falling (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * bernsteinBasis n k x =
      (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 := by
  match n with
  | 0 => simp [bernsteinBasis]
  | 1 =>
    simp [Finset.sum_range_succ, bernsteinBasis]
  | m + 2 =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_one, sub_self, zero_mul, mul_zero, add_zero]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) * bernsteinBasis (m + 2) (k + 1 + 1) x =
          ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * x ^ 2 * bernsteinBasis m k x := by
      intro k _
      unfold bernsteinBasis
      have h1 : (k + 2) * Nat.choose (m + 2) (k + 2) = (m + 2) * Nat.choose (m + 1) (k + 1) :=
        choose_absorb (m + 1) (k + 1)
      have h2 : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k :=
        choose_absorb m k
      have hch : (k + 2) * (k + 1) * Nat.choose (m + 2) (k + 2) = (m + 2) * (m + 1) * Nat.choose m k := by
        calc (k + 2) * (k + 1) * Nat.choose (m + 2) (k + 2)
            = (k + 1) * ((k + 2) * Nat.choose (m + 2) (k + 2)) := by ring
          _ = (k + 1) * ((m + 2) * Nat.choose (m + 1) (k + 1)) := by rw [h1]
          _ = (m + 2) * ((k + 1) * Nat.choose (m + 1) (k + 1)) := by ring
          _ = (m + 2) * ((m + 1) * Nat.choose m k) := by rw [h2]
          _ = (m + 2) * (m + 1) * Nat.choose m k := by ring
      have hchR : (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1)) *
            (Nat.choose (m + 2) (k + 1 + 1) : ℝ) =
          (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) * (Nat.choose m k : ℝ) := by
        have hc : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 2) (k + 2) : ℝ) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by exact_mod_cast hch
        push_cast at hc ⊢
        linarith
      have hsub : m + 2 - (k + 1 + 1) = m - k := by omega
      have hpow : x ^ (k + 1 + 1) = x ^ 2 * x ^ k := by ring
      rw [hsub, hpow]
      calc
        ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
            ((Nat.choose (m + 2) (k + 1 + 1) : ℝ) * (x ^ 2 * x ^ k) * (1 - x) ^ (m - k))
            = (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
                (Nat.choose (m + 2) (k + 1 + 1) : ℝ)) * (x ^ 2 * x ^ k * (1 - x) ^ (m - k)) := by ring
        _ = (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) *
                (Nat.choose m k : ℝ)) * (x ^ 2 * x ^ k * (1 - x) ^ (m - k)) := by rw [hchR]
        _ = ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * x ^ 2 *
                ((Nat.choose m k : ℝ) * x ^ k * (1 - x) ^ (m - k)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, bernstein_moment_zero m x, mul_one]

/-- **Exact Bernstein Variance Identity**:
    For every `n ≥ 1` and `x : ℝ`,
    `∑_{k=0}^n (k / n - x)^2 * B_{n,k}(x) = x * (1 - x) / n`,
    and for `x ∈ [0, 1]`, `x * (1 - x) / n ≤ 1 / (4 * n)`. -/
theorem bernstein_variance {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ) - x) ^ 2 * bernsteinBasis n k x) =
      x * (1 - x) / (n : ℝ) ∧
    (0 ≤ x → x ≤ 1 → x * (1 - x) / (n : ℝ) ≤ 1 / (4 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hexpand : ∀ k ∈ Finset.range (n + 1),
      ((k : ℝ) / (n : ℝ) - x) ^ 2 * bernsteinBasis n k x =
        (1 / ((n : ℝ) ^ 2)) * ((k : ℝ) * ((k : ℝ) - 1) * bernsteinBasis n k x) +
        ((1 - 2 * (n : ℝ) * x) / ((n : ℝ) ^ 2)) * ((k : ℝ) * bernsteinBasis n k x) +
        x ^ 2 * bernsteinBasis n k x := by
    intro k _
    field_simp
    ring
  refine ⟨?_, fun hx0 hx1 => ?_⟩
  · rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        bernstein_moment_falling n x, bernstein_moment_one n x, bernstein_moment_zero n x]
    field_simp
    ring
  · have hq : 4 * (x * (1 - x)) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
    have h4n : (0 : ℝ) < 4 * (n : ℝ) := by positivity
    rw [div_le_div_iff₀ hn_pos h4n]
    nlinarith

/-- **Popoviciu's Quantitative Modulus-of-Continuity Rate (1935)** (proved 100% from scratch):
    Suppose `f : ℝ → ℝ` has oscillation bounded by `ω ≥ 0` on every subinterval of `[0, 1]` of
    length `≤ δ` (`δ > 0`), meaning `∀ u v ∈ [0, 1], |u - v| ≤ δ → |f u - f v| ≤ ω`.
    Then for EVERY `n ≥ 1` and EVERY `x ∈ [0, 1]`:
    1. `|(bernsteinPolynomial f n).eval x - f x| ≤ ω * (1 + 1 / (4 * n * δ ^ 2))`;
    2. At the canonical Popoviciu scale `δ = 1 / √n`:
       `|(bernsteinPolynomial f n).eval x - f x| ≤ (5 / 4) * ω`. -/
theorem popoviciu_bernstein_bound {f : ℝ → ℝ} {δ ω : ℝ}
    (hδ : 0 < δ) (hω : 0 ≤ ω)
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| ≤ δ → |f u - f v| ≤ ω)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(bernsteinPolynomial f n).eval x - f x| ≤ ω * (1 + 1 / (4 * (n : ℝ) * δ ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Subadditivity of modulus on [0, 1]: for ANY u, v ∈ [0, 1],
  --   |f u - f v| ≤ ω * (1 + (u - v)^2 / δ^2)!
  have hsubadd : ∀ (m : ℕ) (u v : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      |u - v| ≤ ((m : ℝ) + 1) * δ → |f u - f v| ≤ ((m : ℝ) + 1) * ω := by
    intro m
    induction m with
    | zero =>
      intro u v hu hv hdist
      simp only [Nat.cast_zero, zero_add, one_mul] at hdist ⊢
      exact hmod u hu v hv hdist
    | succ m ih =>
      intro u v hu hv hdist
      -- Interpolate w on segment [u, v] at distance ≤ δ from u!
      let t : ℝ := 1 / ((m : ℝ) + 2)
      let w : ℝ := u + t * (v - u)
      have ht0 : 0 < t := by positivity
      have ht1 : t ≤ 1 := by
        dsimp only [t]
        rw [div_le_one (by positivity)]
        linarith
      have hw : w ∈ Set.Icc (0 : ℝ) 1 := by
        have h1 : w = (1 - t) * u + t * v := by dsimp only [w]; ring
        rw [h1]
        exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
      have huw : |u - w| ≤ δ := by
        have h1 : u - w = - (t * (v - u)) := by dsimp only [w]; ring
        rw [h1, abs_neg, abs_mul, abs_of_pos ht0, abs_sub_comm]
        have h2 : (m : ℝ) + 2 = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hden : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        dsimp only [t]
        rw [one_div, inv_mul_le_iff₀ hden, h2]
        exact hdist
      have hwv : |w - v| ≤ ((m : ℝ) + 1) * δ := by
        have h1 : w - v = (1 - t) * (u - v) := by dsimp only [w]; ring
        rw [h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
        have h1t : 1 - t = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
          dsimp only [t]; field_simp; ring
        rw [h1t]
        have h2 : (m : ℝ) + 2 = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hden : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        have hle : |u - v| ≤ ((m : ℝ) + 2) * δ := by rw [h2]; exact hdist
        nlinarith
      have htri : |f u - f v| ≤ |f u - f w| + |f w - f v| := by
        have : f u - f v = (f u - f w) + (f w - f v) := by ring
        rw [this]; exact abs_add_le _ _
      have hstep1 := hmod u hu w hw huw
      have hstep2 := ih w v hw hv hwv
      push_cast
      linarith
  have hquad : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f u - f x| ≤ ω * (1 + (u - x) ^ 2 / δ ^ 2) := by
    intro u hu
    by_cases hle : |u - x| ≤ δ
    · have h1 := hmod u hu x hx hle
      have h2 : 0 ≤ (u - x) ^ 2 / δ ^ 2 := by positivity
      nlinarith
    · have hgt : δ < |u - x| := not_le.mp hle
      let q : ℝ := |u - x| / δ
      have hq1 : 1 < q := (one_lt_div hδ).mpr hgt
      let m : ℕ := Nat.floor q
      have hm_le : (m : ℝ) ≤ q := Nat.floor_le (by linarith)
      have hm_gt : q < (m : ℝ) + 1 := Nat.lt_floor_add_one q
      have hdist : |u - x| ≤ ((m : ℝ) + 1) * δ := by
        have := (div_lt_iff₀ hδ).mp hm_gt
        linarith
      have h1 := hsubadd m u x hu hx hdist
      have hq_le_sq : q ≤ q ^ 2 := by nlinarith
      have hq2 : q ^ 2 = (u - x) ^ 2 / δ ^ 2 := by
        dsimp only [q]
        rw [div_pow, sq_abs]
      nlinarith
  -- Step 2: Weighted sum over Bernstein basis using 0th moment = 1 and exact variance ≤ 1/(4n)!
  rw [bernsteinPolynomial_eval]
  have hdiff : (∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / (n : ℝ)) * bernsteinBasis n k x) - f x =
      ∑ k ∈ Finset.range (n + 1), (f ((k : ℝ) / (n : ℝ)) - f x) * bernsteinBasis n k x := by
    have hfx : f x = ∑ k ∈ Finset.range (n + 1), f x * bernsteinBasis n k x := by
      rw [← Finset.mul_sum, bernstein_moment_zero n x, mul_one]
    conv_lhs => rw [hfx]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hdiff]
  have hterm_le : ∀ k ∈ Finset.range (n + 1),
      |(f ((k : ℝ) / (n : ℝ)) - f x) * bernsteinBasis n k x| ≤
        ω * (1 + ((k : ℝ) / (n : ℝ) - x) ^ 2 / δ ^ 2) * bernsteinBasis n k x := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkn_Icc : (k : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk_le)⟩
    have hb_nn : 0 ≤ bernsteinBasis n k x := bernsteinBasis_nonneg hx.1 hx.2
    rw [abs_mul, abs_of_nonneg hb_nn]
    exact mul_le_mul_of_nonneg_right (hquad _ hkn_Icc) hb_nn
  have hvar := bernstein_variance hn x
  have hsum_bound :
      (∑ k ∈ Finset.range (n + 1), ω * (1 + ((k : ℝ) / (n : ℝ) - x) ^ 2 / δ ^ 2) * bernsteinBasis n k x) =
        ω * (1 + (x * (1 - x) / (n : ℝ)) / δ ^ 2) := by
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        ω * (1 + ((k : ℝ) / (n : ℝ) - x) ^ 2 / δ ^ 2) * bernsteinBasis n k x =
          ω * bernsteinBasis n k x +
          (ω / δ ^ 2) * (((k : ℝ) / (n : ℝ) - x) ^ 2 * bernsteinBasis n k x) := by
      intro k _; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        bernstein_moment_zero n x, hvar.1]
    ring
  calc
    |∑ k ∈ Finset.range (n + 1), (f ((k : ℝ) / (n : ℝ)) - f x) * bernsteinBasis n k x|
        ≤ ∑ k ∈ Finset.range (n + 1), |(f ((k : ℝ) / (n : ℝ)) - f x) * bernsteinBasis n k x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), ω * (1 + ((k : ℝ) / (n : ℝ) - x) ^ 2 / δ ^ 2) * bernsteinBasis n k x :=
          Finset.sum_le_sum hterm_le
    _ = ω * (1 + (x * (1 - x) / (n : ℝ)) / δ ^ 2) := hsum_bound
    _ ≤ ω * (1 + (1 / (4 * (n : ℝ))) / δ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (div_le_div_of_nonneg_right (hvar.2 hx.1 hx.2) (sq_nonneg δ))) hω
    _ = ω * (1 + 1 / (4 * (n : ℝ) * δ ^ 2)) := by
          rw [div_div]

/-- **Popoviciu's `5/4` Theorem (1935)**: at `δ = 1 / √n`, `|B_n(f)(x) - f(x)| ≤ (5 / 4) * ω`. -/
theorem popoviciu_five_fourths {f : ℝ → ℝ} {ω : ℝ} {n : ℕ} (hn : 1 ≤ n) (hω : 0 ≤ ω)
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |u - v| ≤ 1 / Real.sqrt (n : ℝ) → |f u - f v| ≤ ω)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(bernsteinPolynomial f n).eval x - f x| ≤ (5 / 4 : ℝ) * ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hδ : 0 < 1 / Real.sqrt (n : ℝ) := by positivity
  have h := popoviciu_bernstein_bound hδ hω hmod hn hx
  have hsq : (1 / Real.sqrt (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hn_pos)]
  rw [hsq] at h
  have hsimp : 4 * (n : ℝ) * (1 / (n : ℝ)) = 4 := by field_simp
  rw [hsimp] at h
  linarith

/-- **Bernstein's Constructive Weierstrass Uniform Approximation Theorem (1912)**
    (proved 100% from scratch):
    For every function `f : ℝ → ℝ` continuous on `[0, 1]` and every `ε > 0`, there exists `N : ℕ`
    such that for ALL `n ≥ N` and ALL `x ∈ [0, 1]`,
    `|(bernsteinPolynomial f n).eval x - f x| < ε`. -/
theorem bernstein_weierstrass_uniform {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(bernsteinPolynomial f n).eval x - f x| < ε := by
  -- By Heine-Cantor, f is uniformly continuous on compact [0, 1]
  have huc : UniformContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hmod_lt⟩ := huc (ε / 2) (by linarith)
  -- Pick N ≥ 1 large enough that 1 / (4 * N * (δ / 2)^2) < 1 (i.e. N > 1 / δ^2)!
  let δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := by positivity
  have hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| ≤ δ' → |f u - f v| ≤ ε / 2 := by
    intro u hu v hv hle
    have hlt : dist u v < δ := by rw [Real.dist_eq]; dsimp only [δ'] at hle; linarith
    have hfv := hmod_lt u hu v hv hlt
    rw [Real.dist_eq] at hfv
    exact le_of_lt hfv
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / (4 * δ' ^ 2))
  refine ⟨max 1 N0, fun n hn x hx => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N0) hn
  have hN0_le : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right 1 N0) hn)
  have hbound := popoviciu_bernstein_bound hδ' (by linarith : 0 ≤ ε / 2) hmod hn1 hx
  have hsmall : 1 / (4 * (n : ℝ) * δ' ^ 2) < 1 := by
    have hden : 0 < 4 * (n : ℝ) * δ' ^ 2 := by positivity
    rw [div_lt_one hden]
    have h1 : 1 < (N0 : ℝ) * (4 * δ' ^ 2) := (div_lt_iff₀ (by positivity : 0 < 4 * δ' ^ 2)).mp hN0
    nlinarith
  nlinarith

end BernsteinPopoviciu
