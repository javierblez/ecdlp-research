import Mathlib

/-!
# Fejér's Kernel Positivity, Quantitative Tail Decay, and Uniform Fourier Approximation Theorem (1904)

We formalize **Fejér's Theorem (1904)**, **Weierstrass's Trigonometric Polynomial Density Theorem**,
and the **Uniqueness of Fourier Series for Continuous `2π`-Periodic Functions** 100% from scratch in
Lean 4 + Mathlib, proving every analytic and trigonometric step explicitly:

1. **Dirichlet Kernel Closed Form** (`dirichletKernel_mul_sin_half`):
   For `D_n(x) = 1 + 2 ∑_{k=1}^n cos(k x)`, we prove by exact telescoping sum that
   `D_n(x) * sin(x / 2) = sin((n + 1/2) x)` for all `n : ℕ` and `x : ℝ`.
2. **Fejér Kernel Exact Closed Form** (`fejerKernel_mul_sin_sq`):
   For `F_N(x) = (1 / N) ∑_{n=0}^{N-1} D_n(x)` (`N ≥ 1`), we prove by a second exact telescoping sum that
   `N * F_N(x) * sin(x / 2)^2 = sin(N x / 2)^2` for all `x : ℝ`.
3. **Everywhere Nonnegativity** (`fejerKernel_nonneg`):
   `0 ≤ F_N(x)` for every `x : ℝ`, handling both `sin(x / 2) ≠ 0` and the removable singularities
   `sin(x / 2) = 0` (where `F_N(x) = N`).
4. **Exact Unit Normalization** (`dirichletKernel_integral`, `fejerKernel_integral`):
   `(1 / (2π)) ∫_{-π}^{π} D_n(t) dt = 1` and `(1 / (2π)) ∫_{-π}^{π} F_N(t) dt = 1`.
5. **Jordan's Inequality & Quantitative Tail Decay** (`jordan_sin_lower_bound`, `fejerKernel_tail_bound`):
   Proving `(2 / π) t ≤ sin t` on `[0, π / 2]` via the Mean Value Theorem and monotonicity of `cos`,
   we deduce the exact quantitative Fejér tail bound
   `F_N(t) ≤ π^2 / (N * δ^2)` for all `t ∈ [-π, π]` with `|t| ≥ δ > 0`.
6. **Exact Cesàro-Mean / Convolution Identity** (`cesaroFourier_eq_fejerConv`):
   For any continuous `2π`-periodic function `f : ℝ → ℝ`, the Cesàro average of its real Fourier
   partial sums equals the Fejér convolution integral:
   `(1 / N) ∑_{n=0}^{N-1} S_n(f, x) = (1 / (2π)) ∫_{-π}^{π} f(x - t) F_N(t) dt`.
7. **Quantitative Uniform Convergence Bound** (`fejer_quantitative_bound`):
   If `|f(y)| ≤ M` globally and `|f(y - t) - f(y)| ≤ η` for `|t| ≤ δ`, then for every `N ≥ 1` and `x : ℝ`,
   `|σ_N(f, x) - f(x)| ≤ η + 2 M π^2 / (N δ^2)`.
8. **Fejér's Uniform Convergence Theorem (1904)** (`fejer_uniform_convergence`),
   **Weierstrass's Trigonometric Polynomial Density Theorem** (`trigonometric_polynomial_approximation`),
   and **Uniqueness of Fourier Series** (`fourier_coefficients_zero_imp_eq_zero`).
-/

namespace FejerFourier

open scoped BigOperators
open Real Finset

/-- The `n`-th Dirichlet kernel `D_n(x) = 1 + 2 ∑_{k=1}^n cos(k x)` (normalized so its
    average over `[-π, π]` is `1`). -/
noncomputable def dirichletKernel (n : ℕ) (x : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ range n, Real.cos (((k + 1 : ℕ) : ℝ) * x)

/-- The `N`-th Fejér kernel `F_N(x) = (1 / N) ∑_{n=0}^{N-1} D_n(x)`. -/
noncomputable def fejerKernel (N : ℕ) (x : ℝ) : ℝ :=
  (∑ n ∈ range N, dirichletKernel n x) / (N : ℝ)

/-- Real cosine Fourier coefficient `a_k(f) = (1 / π) ∫_{-π}^{π} f(u) cos(k u) du`. -/
noncomputable def fourierCos (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (∫ u in (-Real.pi)..Real.pi, f u * Real.cos ((k : ℝ) * u)) / Real.pi

/-- Real sine Fourier coefficient `b_k(f) = (1 / π) ∫_{-π}^{π} f(u) sin(k u) du`. -/
noncomputable def fourierSin (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (∫ u in (-Real.pi)..Real.pi, f u * Real.sin ((k : ℝ) * u)) / Real.pi

/-- The `n`-th real Fourier partial sum `S_n(f, x)`. -/
noncomputable def fourierPartialSum (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  fourierCos f 0 / 2 +
    ∑ k ∈ range n,
      (fourierCos f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * x) +
       fourierSin f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * x))

/-- The `N`-th Fejér Cesàro mean `σ_N(f, x) = (1 / N) ∑_{n=0}^{N-1} S_n(f, x)`. -/
noncomputable def cesaroFourier (f : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (∑ n ∈ range N, fourierPartialSum f n x) / (N : ℝ)

/-- Fejér convolution integral `(1 / (2π)) ∫_{-π}^{π} f(x - t) F_N(t) dt`. -/
noncomputable def fejerConv (f : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (∫ t in (-Real.pi)..Real.pi, f (x - t) * fejerKernel N t) / (2 * Real.pi)

/-! ### Part 1: Exact Trigonometric Closed Forms & Positivity -/

private lemma two_cos_mul_sin (A B : ℝ) :
    2 * Real.cos A * Real.sin B = Real.sin (A + B) - Real.sin (A - B) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

private lemma two_sin_mul_sin (A B : ℝ) :
    2 * Real.sin A * Real.sin B = Real.cos (A - B) - Real.cos (A + B) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- **Dirichlet Kernel Closed Form**:
    `D_n(x) * sin(x / 2) = sin((n + 1/2) * x)` for every `n : ℕ` and `x : ℝ`. -/
theorem dirichletKernel_mul_sin_half (n : ℕ) (x : ℝ) :
    dirichletKernel n x * Real.sin (x / 2) = Real.sin (((n : ℝ) + 1 / 2) * x) := by
  induction n with
  | zero =>
    simp [dirichletKernel, div_eq_inv_mul]
  | succ n ih =>
    unfold dirichletKernel at ih ⊢
    rw [Finset.sum_range_succ]
    have hstep :
        2 * Real.cos (((n + 1 : ℕ) : ℝ) * x) * Real.sin (x / 2) =
          Real.sin ((((n + 1 : ℕ) : ℝ) + 1 / 2) * x) -
          Real.sin (((n : ℝ) + 1 / 2) * x) := by
      have h1 := two_cos_mul_sin (((n + 1 : ℕ) : ℝ) * x) (x / 2)
      have ha : ((n + 1 : ℕ) : ℝ) * x + x / 2 = (((n + 1 : ℕ) : ℝ) + 1 / 2) * x := by
        push_cast; ring
      have hb : ((n + 1 : ℕ) : ℝ) * x - x / 2 = ((n : ℝ) + 1 / 2) * x := by
        push_cast; ring
      rw [ha, hb] at h1
      exact h1
    calc
      (1 + 2 * (∑ k ∈ range n, Real.cos (((k + 1 : ℕ) : ℝ) * x) +
          Real.cos (((n + 1 : ℕ) : ℝ) * x))) * Real.sin (x / 2)
          = (1 + 2 * ∑ k ∈ range n, Real.cos (((k + 1 : ℕ) : ℝ) * x)) * Real.sin (x / 2) +
            2 * Real.cos (((n + 1 : ℕ) : ℝ) * x) * Real.sin (x / 2) := by ring
      _ = Real.sin (((n : ℝ) + 1 / 2) * x) +
            (Real.sin ((((n + 1 : ℕ) : ℝ) + 1 / 2) * x) -
             Real.sin (((n : ℝ) + 1 / 2) * x)) := by rw [ih, hstep]
      _ = Real.sin ((((n + 1 : ℕ) : ℝ) + 1 / 2) * x) := by ring

private lemma sum_dirichletKernel_mul_sin_sq (N : ℕ) (x : ℝ) :
    (∑ n ∈ range N, dirichletKernel n x) * Real.sin (x / 2) ^ 2 =
      Real.sin ((N : ℝ) * x / 2) ^ 2 := by
  have h2 :
      2 * ((∑ n ∈ range N, dirichletKernel n x) * Real.sin (x / 2) ^ 2) =
        1 - Real.cos ((N : ℝ) * x) := by
    induction N with
    | zero =>
      simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hterm :
          2 * (dirichletKernel N x * Real.sin (x / 2) ^ 2) =
            Real.cos ((N : ℝ) * x) - Real.cos (((N + 1 : ℕ) : ℝ) * x) := by
        have hD := dirichletKernel_mul_sin_half N x
        have h1 := two_sin_mul_sin (((N : ℝ) + 1 / 2) * x) (x / 2)
        have ha : ((N : ℝ) + 1 / 2) * x - x / 2 = (N : ℝ) * x := by ring
        have hb : ((N : ℝ) + 1 / 2) * x + x / 2 = ((N + 1 : ℕ) : ℝ) * x := by
          push_cast; ring
        rw [ha, hb] at h1
        calc
          2 * (dirichletKernel N x * Real.sin (x / 2) ^ 2)
              = 2 * (dirichletKernel N x * Real.sin (x / 2)) * Real.sin (x / 2) := by ring
          _ = 2 * Real.sin (((N : ℝ) + 1 / 2) * x) * Real.sin (x / 2) := by rw [hD]
          _ = Real.cos ((N : ℝ) * x) - Real.cos (((N + 1 : ℕ) : ℝ) * x) := h1
      calc
        2 * ((∑ n ∈ range N, dirichletKernel n x + dirichletKernel N x) * Real.sin (x / 2) ^ 2)
            = 2 * ((∑ n ∈ range N, dirichletKernel n x) * Real.sin (x / 2) ^ 2) +
              2 * (dirichletKernel N x * Real.sin (x / 2) ^ 2) := by ring
        _ = (1 - Real.cos ((N : ℝ) * x)) +
              (Real.cos ((N : ℝ) * x) - Real.cos (((N + 1 : ℕ) : ℝ) * x)) := by rw [ih, hterm]
        _ = 1 - Real.cos (((N + 1 : ℕ) : ℝ) * x) := by ring
  have hcos : 1 - Real.cos ((N : ℝ) * x) = 2 * Real.sin ((N : ℝ) * x / 2) ^ 2 := by
    have harg : (N : ℝ) * x = 2 * ((N : ℝ) * x / 2) := by ring
    conv_lhs => rw [harg, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq ((N : ℝ) * x / 2)
    linarith
  rw [hcos] at h2
  linarith

/-- **Fejér Kernel Exact Closed Form**:
    For every `N ≥ 1` and `x : ℝ`, `N * F_N(x) * sin(x / 2)^2 = sin(N * x / 2)^2`. -/
theorem fejerKernel_mul_sin_sq {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    (N : ℝ) * fejerKernel N x * Real.sin (x / 2) ^ 2 = Real.sin ((N : ℝ) * x / 2) ^ 2 := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold fejerKernel
  rw [mul_div_cancel₀ _ hNpos]
  exact sum_dirichletKernel_mul_sin_sq N x

private lemma cos_nat_mul_eq_one_of_sin_half_eq_zero {x : ℝ} (hs : Real.sin (x / 2) = 0) :
    ∀ k : ℕ, Real.cos ((k : ℝ) * x) = 1 ∧ Real.sin ((k : ℝ) * x) = 0 := by
  have hcosx : Real.cos x = 1 := by
    have hx : x = 2 * (x / 2) := by ring
    rw [hx, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    rw [hs] at hsc
    linarith
  have hsinx : Real.sin x = 0 := by
    have hx : x = 2 * (x / 2) := by ring
    rw [hx, Real.sin_two_mul, hs]
    ring
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have harg : ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x := by push_cast; ring
    rw [harg, Real.cos_add, Real.sin_add, ih.1, ih.2, hcosx, hsinx]
    constructor <;> ring

/-- **Fejér Kernel Value at Singularities**: when `sin(x / 2) = 0`, `F_N(x) = N`. -/
theorem fejerKernel_of_sin_half_eq_zero {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hs : Real.sin (x / 2) = 0) :
    fejerKernel N x = (N : ℝ) := by
  have hD : ∀ n : ℕ, dirichletKernel n x = 2 * (n : ℝ) + 1 := by
    intro n
    unfold dirichletKernel
    have hsum : ∑ k ∈ range n, Real.cos (((k + 1 : ℕ) : ℝ) * x) = (n : ℝ) := by
      have : ∀ k ∈ range n, Real.cos (((k + 1 : ℕ) : ℝ) * x) = 1 := fun k _ =>
        (cos_nat_mul_eq_one_of_sin_half_eq_zero hs (k + 1)).1
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum]
    ring
  have hsumD : ∀ M : ℕ, ∑ n ∈ range M, dirichletKernel n x = (M : ℝ) ^ 2 := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hD m]
      push_cast
      ring
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold fejerKernel
  rw [hsumD N, sq, mul_div_cancel_right₀ _ hNpos]

/-- **Fejér Kernel Nonnegativity** (everywhere on `ℝ`, including `x ∈ 2πℤ`):
    `0 ≤ F_N(x)` for all `N ≥ 1` and all `x : ℝ`. -/
theorem fejerKernel_nonneg {N : ℕ} (hN : 1 ≤ N) (x : ℝ) : 0 ≤ fejerKernel N x := by
  by_cases hs : Real.sin (x / 2) = 0
  · rw [fejerKernel_of_sin_half_eq_zero hN hs]
    exact Nat.cast_nonneg N
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_pos : 0 < Real.sin (x / 2) ^ 2 := sq_pos_of_ne_zero hs
    have hprod : 0 ≤ (N : ℝ) * fejerKernel N x * Real.sin (x / 2) ^ 2 := by
      rw [fejerKernel_mul_sin_sq hN x]
      exact sq_nonneg _
    have hN_mul : 0 ≤ (N : ℝ) * fejerKernel N x :=
      nonneg_of_mul_nonneg_left hprod hsq_pos
    exact nonneg_of_mul_nonneg_right hN_mul hNpos

/-! ### Part 2: Continuity, Periodicity, and Exact Unit Integral -/

private lemma continuous_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j u hj ih =>
    have h1 : (fun x => ∑ r ∈ insert j u, f r x) = fun x => f j x + ∑ r ∈ u, f r x := by
      funext x; exact Finset.sum_insert hj
    rw [h1]
    exact (hf j (Finset.mem_insert_self j u)).add
      (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))

private lemma integral_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i t, f j x) = fun x => f i x + ∑ j ∈ t, f j x := by
      funext x; exact Finset.sum_insert hi
    have hti := intervalIntegrable_sum_aux t f a b fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [h1, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i t)) hti,
        Finset.sum_insert hi, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma cos_add_nat_mul_two_pi_aux (y : ℝ) (k : ℕ) :
    Real.cos (y + (k : ℝ) * (2 * Real.pi)) = Real.cos y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have harg : y + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (y + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [harg, Real.cos_add_two_pi, ih]

lemma dirichletKernel_continuous (n : ℕ) : Continuous (dirichletKernel n) := by
  unfold dirichletKernel
  refine continuous_const.add (continuous_const.mul
    (continuous_sum_aux (range n) (fun k x => Real.cos (((k + 1 : ℕ) : ℝ) * x)) fun k _ => ?_))
  exact Real.continuous_cos.comp (continuous_const.mul continuous_id)

lemma fejerKernel_continuous (N : ℕ) : Continuous (fejerKernel N) := by
  unfold fejerKernel
  exact (continuous_sum_aux (range N) (fun n x => dirichletKernel n x)
    fun n _ => dirichletKernel_continuous n).div_const _

lemma dirichletKernel_periodic (n : ℕ) : Function.Periodic (dirichletKernel n) (2 * Real.pi) := by
  intro x
  dsimp only [dirichletKernel]
  have hsum : ∑ k ∈ range n, Real.cos (((k + 1 : ℕ) : ℝ) * (x + 2 * Real.pi)) =
      ∑ k ∈ range n, Real.cos (((k + 1 : ℕ) : ℝ) * x) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have harg : ((k + 1 : ℕ) : ℝ) * (x + 2 * Real.pi) =
        ((k + 1 : ℕ) : ℝ) * x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
    rw [harg, cos_add_nat_mul_two_pi_aux]
  rw [hsum]

lemma fejerKernel_periodic (N : ℕ) : Function.Periodic (fejerKernel N) (2 * Real.pi) := by
  intro x
  dsimp only [fejerKernel]
  have hsum : ∑ n ∈ range N, dirichletKernel n (x + 2 * Real.pi) =
      ∑ n ∈ range N, dirichletKernel n x :=
    Finset.sum_congr rfl fun n _ => dirichletKernel_periodic n x
  rw [hsum]

private lemma integral_cos_nat_mul_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * t) = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun u => Real.sin ((k : ℝ) * u) / (k : ℝ)) (Real.cos ((k : ℝ) * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun u => (k : ℝ) * u) (k : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (k : ℝ)
    have h2 : HasDerivAt (fun u => Real.sin ((k : ℝ) * u)) (Real.cos ((k : ℝ) * t) * (k : ℝ)) t :=
      (Real.hasDerivAt_sin ((k : ℝ) * t)).comp t h1
    simpa [mul_div_cancel_right₀ _ hk_ne] using h2.div_const (k : ℝ)
  have hint : IntervalIntegrable (fun t => Real.cos ((k : ℝ) * t)) MeasureTheory.volume
      (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi k
  have h2 : Real.sin ((k : ℝ) * -Real.pi) = 0 := by
    rw [mul_neg, Real.sin_neg, h1, neg_zero]
  rw [h1, h2]
  ring

/-- **Dirichlet Kernel Unit Average**: `(1 / (2π)) ∫_{-π}^{π} D_n(t) dt = 1`. -/
theorem dirichletKernel_integral (n : ℕ) :
    (∫ t in (-Real.pi)..Real.pi, dirichletKernel n t) / (2 * Real.pi) = 1 := by
  have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
  have hint_sum : IntervalIntegrable
      (fun t => ∑ k ∈ range n, Real.cos (((k + 1 : ℕ) : ℝ) * t)) MeasureTheory.volume
      (-Real.pi) Real.pi :=
    (continuous_sum_aux (range n) (fun k t => Real.cos (((k + 1 : ℕ) : ℝ) * t)) fun k _ =>
      Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hsum_int :
      ∫ t in (-Real.pi)..Real.pi, ∑ k ∈ range n, Real.cos (((k + 1 : ℕ) : ℝ) * t) = 0 := by
    rw [integral_sum_aux]
    · exact Finset.sum_eq_zero fun k _ => integral_cos_nat_mul_eq_zero (by omega)
    · intro k _
      exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  unfold dirichletKernel
  rw [intervalIntegral.integral_add intervalIntegrable_const (hint_sum.const_mul 2),
      intervalIntegral.integral_const_mul, hsum_int, intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, sub_neg_eq_add]
  have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
  rw [h2pi, div_self hpi_ne]

/-- **Fejér Kernel Unit Average**: `(1 / (2π)) ∫_{-π}^{π} F_N(t) dt = 1` for every `N ≥ 1`. -/
theorem fejerKernel_integral {N : ℕ} (hN : 1 ≤ N) :
    (∫ t in (-Real.pi)..Real.pi, fejerKernel N t) / (2 * Real.pi) = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
  unfold fejerKernel
  rw [intervalIntegral.integral_div, integral_sum_aux]
  · have hD : ∀ n ∈ range N, ∫ t in (-Real.pi)..Real.pi, dirichletKernel n t = 2 * Real.pi := by
      intro n _
      have h := dirichletKernel_integral n
      exact (div_eq_one_iff_eq hpi_ne).mp h
    rw [Finset.sum_congr rfl hD, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hN_ne, hpi_ne]
  · intro n _
    exact (dirichletKernel_continuous n).intervalIntegrable _ _

/-! ### Part 3: Jordan's Inequality & Quantitative Fejér Tail Decay -/

/-- **Jordan's Inequality** (proved 100% from scratch via MVT and monotonicity of `cos`):
    `(2 / π) * t ≤ sin t` for all `t ∈ [0, π / 2]`. -/
theorem jordan_sin_lower_bound {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / 2) :
    (2 / Real.pi) * t ≤ Real.sin t := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let g : ℝ → ℝ := fun x => Real.sin x - (2 / Real.pi) * x
  have hg0 : g 0 = 0 := by simp [g]
  have hgpi : g (Real.pi / 2) = 0 := by
    simp only [g, Real.sin_pi_div_two]
    field_simp [ne_of_gt hpi_pos]
    ring
  have hg_cont : Continuous g := Real.continuous_sin.sub (continuous_const.mul continuous_id)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.cos x - 2 / Real.pi) x := by
    intro x
    have h1 := Real.hasDerivAt_sin x
    have h2 : HasDerivAt (fun u => (2 / Real.pi) * u) (2 / Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 / Real.pi)
    exact h1.sub h2
  by_contra hlt
  push Not at hlt
  have hgt : g t < 0 := by dsimp only [g]; linarith
  have ht0_lt : 0 < t := by
    rcases eq_or_lt_of_le ht0 with rfl | h
    · linarith [hg0]
    · exact h
  have htpi_lt : t < Real.pi / 2 := by
    rcases eq_or_lt_of_le htpi with rfl | h
    · linarith [hgpi]
    · exact h
  obtain ⟨c₁, ⟨hc₁0, hc₁t⟩, hslope₁⟩ :=
    exists_hasDerivAt_eq_slope g (fun x => Real.cos x - 2 / Real.pi) ht0_lt
      hg_cont.continuousOn (fun x _ => hg_deriv x)
  obtain ⟨c₂, ⟨hc₂t, hc₂pi⟩, hslope₂⟩ :=
    exists_hasDerivAt_eq_slope g (fun x => Real.cos x - 2 / Real.pi) htpi_lt
      hg_cont.continuousOn (fun x _ => hg_deriv x)
  have hcos₁ : Real.cos c₁ < 2 / Real.pi := by
    have hneg : (g t - g 0) / (t - 0) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  have hcos₂ : 2 / Real.pi < Real.cos c₂ := by
    have hpos : 0 < (g (Real.pi / 2) - g t) / (Real.pi / 2 - t) :=
      div_pos (by linarith) (by linarith)
    linarith
  have hanti : Real.cos c₂ < Real.cos c₁ :=
    Real.strictAntiOn_cos ⟨le_of_lt hc₁0, by linarith⟩ ⟨by linarith, by linarith⟩ (lt_trans hc₁t hc₂t)
  linarith

/-- **Quantitative Fejér Kernel Tail Bound**:
    For every `N ≥ 1`, `δ > 0`, and `t ∈ [-π, π]` with `δ ≤ |t|`,
    `F_N(t) ≤ π^2 / (N * δ^2)`. -/
theorem fejerKernel_tail_bound {N : ℕ} (hN : 1 ≤ N) {δ t : ℝ}
    (hδ : 0 < δ) (ht_lo : -Real.pi ≤ t) (ht_hi : t ≤ Real.pi) (ht_abs : δ ≤ |t|) :
    fejerKernel N t ≤ Real.pi ^ 2 / ((N : ℝ) * δ ^ 2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have htabs_le : |t| ≤ Real.pi := abs_le.mpr ⟨ht_lo, ht_hi⟩
  have hhalf_pos : 0 ≤ |t| / 2 := by positivity
  have hhalf_le : |t| / 2 ≤ Real.pi / 2 := by linarith
  have hjordan : (2 / Real.pi) * (|t| / 2) ≤ Real.sin (|t| / 2) :=
    jordan_sin_lower_bound hhalf_pos hhalf_le
  have hsin_abs_eq : |Real.sin (t / 2)| = Real.sin (|t| / 2) := by
    by_cases ht0 : 0 ≤ t
    · rw [abs_of_nonneg ht0]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    · push Not at ht0
      rw [abs_of_neg ht0]
      have harg : -t / 2 = -(t / 2) := by ring
      rw [harg, Real.sin_neg, ← abs_neg]
      exact abs_of_nonneg (by
        have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -t / 2) (by linarith) (by linarith)
        rwa [harg, Real.sin_neg] at hnn)
  have hlow : δ / Real.pi ≤ |Real.sin (t / 2)| := by
    rw [hsin_abs_eq]
    have h1 : δ / Real.pi ≤ |t| / Real.pi := div_le_div_of_nonneg_right ht_abs (le_of_lt hpi_pos)
    have h2 : (2 / Real.pi) * (|t| / 2) = |t| / Real.pi := by field_simp [ne_of_gt hpi_pos]
    linarith
  have hsq_low : (δ / Real.pi) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
    have h1 : (δ / Real.pi) ^ 2 ≤ |Real.sin (t / 2)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    rwa [sq_abs] at h1
  have hsin_sq_pos : 0 < Real.sin (t / 2) ^ 2 := lt_of_lt_of_le (by positivity) hsq_low
  have hnum_le : Real.sin ((N : ℝ) * t / 2) ^ 2 ≤ 1 := by
    have hsc := Real.sin_sq_add_cos_sq ((N : ℝ) * t / 2)
    nlinarith [sq_nonneg (Real.cos ((N : ℝ) * t / 2))]
  have hiden := fejerKernel_mul_sin_sq hN t
  have hfejer_le : fejerKernel N t ≤ 1 / ((N : ℝ) * Real.sin (t / 2) ^ 2) := by
    rw [le_div_iff₀ (mul_pos hNpos hsin_sq_pos)]
    linarith
  have hfrac_le : 1 / ((N : ℝ) * Real.sin (t / 2) ^ 2) ≤ Real.pi ^ 2 / ((N : ℝ) * δ ^ 2) := by
    rw [div_le_div_iff₀ (mul_pos hNpos hsin_sq_pos) (mul_pos hNpos (sq_pos_of_pos hδ))]
    have hclear : δ ^ 2 ≤ Real.pi ^ 2 * Real.sin (t / 2) ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hpi_pos)] at hsq_low
      linarith
    nlinarith
  exact le_trans hfejer_le hfrac_le

/-! ### Part 4: Exact Identity Between Cesàro Fourier Means & Fejér Convolution -/

private lemma periodic_intervalIntegral_shift {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi)) (x : ℝ) :
    ∫ t in (x - Real.pi)..(x + Real.pi), g t = ∫ t in (-Real.pi)..Real.pi, g t := by
  let H : ℝ → ℝ := fun y => (∫ t in (0 : ℝ)..(y + Real.pi), g t) - (∫ t in (0 : ℝ)..(y - Real.pi), g t)
  have hH_eq : ∀ y : ℝ, H y = ∫ t in (y - Real.pi)..(y + Real.pi), g t := by
    intro y
    dsimp only [H]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (y - Real.pi))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (y - Real.pi) (y + Real.pi))
    linarith
  have hH_deriv : ∀ y : ℝ, HasDerivAt H 0 y := by
    intro y
    have hright : HasDerivAt (fun z => ∫ t in (0 : ℝ)..(z + Real.pi), g t) (g (y + Real.pi)) y := by
      have hf := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (y + Real.pi))
        (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds (y + Real.pi)))
        hg_cont.continuousAt
      have hcomp := hf.comp y ((hasDerivAt_id y).add_const Real.pi)
      simpa only [Function.comp_def, id_eq, mul_one] using hcomp
    have hleft : HasDerivAt (fun z => ∫ t in (0 : ℝ)..(z - Real.pi), g t) (g (y - Real.pi)) y := by
      have hf := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (y - Real.pi))
        (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds (y - Real.pi)))
        hg_cont.continuousAt
      have hcomp := hf.comp y ((hasDerivAt_id y).sub_const Real.pi)
      simpa only [Function.comp_def, id_eq, mul_one] using hcomp
    have hsub := hright.sub hleft
    have hzero : g (y + Real.pi) - g (y - Real.pi) = 0 := by
      have harg : y + Real.pi = (y - Real.pi) + 2 * Real.pi := by ring
      rw [harg, hg_per (y - Real.pi), sub_self]
    rwa [hzero] at hsub
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun y => (hH_deriv y).continuousAt
  have hH_const : H x = H 0 := by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ => 0) hlt
        hH_cont.continuousOn (fun z _ => hH_deriv z)
      have hne : (0 : ℝ) - x ≠ 0 := by linarith
      have : H 0 - H x = 0 := by
        have := (div_eq_zero_iff.mp hc.symm).resolve_right hne
        exact this
      linarith
    · rfl
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ => 0) hgt
        hH_cont.continuousOn (fun z _ => hH_deriv z)
      have hne : x - 0 ≠ 0 := by linarith
      have : H x - H 0 = 0 := by
        have := (div_eq_zero_iff.mp hc.symm).resolve_right hne
        exact this
      linarith
  have h0 : H 0 = ∫ t in (-Real.pi)..Real.pi, g t := by
    rw [hH_eq 0]
    simp
  rw [← hH_eq x, hH_const, h0]

/-- **Dirichlet Convolution Identity**:
    For any continuous `2π`-periodic `f : ℝ → ℝ`, the `n`-th Fourier partial sum equals
    `(1 / (2π)) ∫_{-π}^{π} f(x - t) D_n(t) dt`. -/
theorem fourierPartialSum_eq_dirichletConv {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi)) (n : ℕ) (x : ℝ) :
    fourierPartialSum f n x =
      (∫ t in (-Real.pi)..Real.pi, f (x - t) * dirichletKernel n t) / (2 * Real.pi) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  -- Step 1: Rewrite S_n(f, x) as (1 / 2π) ∫_{-π}^{π} f(u) D_n(x - u) du
  have h1 : fourierPartialSum f n x =
      (∫ u in (-Real.pi)..Real.pi, f u * dirichletKernel n (x - u)) / (2 * Real.pi) := by
    have hterm : ∀ k : ℕ,
        fourierCos f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * x) +
        fourierSin f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * x) =
          (∫ u in (-Real.pi)..Real.pi,
            f u * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * (x - u)))) / (2 * Real.pi) := by
      intro k
      unfold fourierCos fourierSin
      have hc_int : IntervalIntegrable
          (fun u => f u * Real.cos (((k + 1 : ℕ) : ℝ) * u)) MeasureTheory.volume
          (-Real.pi) Real.pi :=
        (hf_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hs_int : IntervalIntegrable
          (fun u => f u * Real.sin (((k + 1 : ℕ) : ℝ) * u)) MeasureTheory.volume
          (-Real.pi) Real.pi :=
        (hf_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hcomb :
          (∫ u in (-Real.pi)..Real.pi, f u * Real.cos (((k + 1 : ℕ) : ℝ) * u)) *
            Real.cos (((k + 1 : ℕ) : ℝ) * x) +
          (∫ u in (-Real.pi)..Real.pi, f u * Real.sin (((k + 1 : ℕ) : ℝ) * u)) *
            Real.sin (((k + 1 : ℕ) : ℝ) * x) =
          ∫ u in (-Real.pi)..Real.pi,
            f u * Real.cos (((k + 1 : ℕ) : ℝ) * (x - u)) := by
        rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
            ← intervalIntegral.integral_add (hc_int.mul_const _) (hs_int.mul_const _)]
        refine intervalIntegral.integral_congr fun u _ => ?_
        have harg : ((k + 1 : ℕ) : ℝ) * (x - u) =
            ((k + 1 : ℕ) : ℝ) * x - ((k + 1 : ℕ) : ℝ) * u := by ring
        rw [harg, Real.cos_sub]
        ring
      have h2 :
          ∫ u in (-Real.pi)..Real.pi, f u * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * (x - u))) =
            2 * ∫ u in (-Real.pi)..Real.pi, f u * Real.cos (((k + 1 : ℕ) : ℝ) * (x - u)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => by ring
      rw [h2, ← hcomb]
      field_simp [hpi_ne]
    have h0 : fourierCos f 0 / 2 =
        (∫ u in (-Real.pi)..Real.pi, f u * 1) / (2 * Real.pi) := by
      unfold fourierCos
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
      ring
    unfold fourierPartialSum
    rw [h0, Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_div, ← add_div]
    refine congrArg (· / (2 * Real.pi)) ?_
    have hsum_int :
        ∑ k ∈ range n, ∫ u in (-Real.pi)..Real.pi,
          f u * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * (x - u))) =
        ∫ u in (-Real.pi)..Real.pi,
          ∑ k ∈ range n, f u * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * (x - u))) := by
      rw [integral_sum_aux]
      intro k _
      exact (hf_cont.mul (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))))).intervalIntegrable _ _
    have hint_left : IntervalIntegrable (fun u => f u * 1) MeasureTheory.volume (-Real.pi) Real.pi :=
      (hf_cont.mul continuous_const).intervalIntegrable _ _
    have hint_right : IntervalIntegrable
        (fun u => ∑ k ∈ range n, f u * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * (x - u))))
        MeasureTheory.volume (-Real.pi) Real.pi :=
      (continuous_sum_aux (range n)
        (fun k u => f u * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * (x - u)))) fun k _ =>
        hf_cont.mul (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))))).intervalIntegrable _ _
    rw [hsum_int, ← intervalIntegral.integral_add hint_left hint_right]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [dirichletKernel]
    rw [mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
    exact congrArg (f u + ·) (Finset.sum_congr rfl fun k _ => by ring)
  -- Step 2: Change of variable t = x - u and 2π-periodicity shift
  rw [h1]
  refine congrArg (· / (2 * Real.pi)) ?_
  have hsub :
      ∫ u in (-Real.pi)..Real.pi, f u * dirichletKernel n (x - u) =
        ∫ t in (x - Real.pi)..(x + Real.pi), f (x - t) * dirichletKernel n t := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t => f (x - t) * dirichletKernel n t) x (a := -Real.pi) (b := Real.pi)
    have hsimp : ∀ u : ℝ, f (x - (x - u)) * dirichletKernel n (x - u) =
        f u * dirichletKernel n (x - u) := fun u => by congr 2; ring
    have hsub_neg : x - -Real.pi = x + Real.pi := by ring
    rw [hsub_neg] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun u _ => (hsimp u).symm
  rw [hsub]
  have hg_cont : Continuous (fun t => f (x - t) * dirichletKernel n t) :=
    (hf_cont.comp (continuous_const.sub continuous_id)).mul (dirichletKernel_continuous n)
  have hg_per : Function.Periodic (fun t => f (x - t) * dirichletKernel n t) (2 * Real.pi) := by
    intro t
    have harg : x - (t + 2 * Real.pi) + 2 * Real.pi = x - t := by ring
    have hf_shift : f (x - (t + 2 * Real.pi)) = f (x - t) := by
      have := hf_per (x - (t + 2 * Real.pi))
      rw [harg] at this
      exact this.symm
    dsimp only
    rw [hf_shift, dirichletKernel_periodic n t]
  exact periodic_intervalIntegral_shift hg_cont hg_per x

/-- **Cesàro Fourier Mean = Fejér Convolution Identity**:
    For every `N ≥ 1` and every continuous `2π`-periodic `f : ℝ → ℝ`,
    `cesaroFourier f N x = fejerConv f N x`. -/
theorem cesaroFourier_eq_fejerConv {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    cesaroFourier f N x = fejerConv f N x := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
  unfold cesaroFourier fejerConv fejerKernel
  rw [Finset.sum_congr rfl fun n _ => fourierPartialSum_eq_dirichletConv hf_cont hf_per n x,
      ← Finset.sum_div, ← integral_sum_aux]
  · have hmul :
        ∫ t in (-Real.pi)..Real.pi, f (x - t) * ((∑ n ∈ range N, dirichletKernel n t) / (N : ℝ)) =
          (∫ t in (-Real.pi)..Real.pi, ∑ n ∈ range N, f (x - t) * dirichletKernel n t) / (N : ℝ) := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hmul]
    field_simp [hN_ne, hpi_ne]
  · intro n _
    exact ((hf_cont.comp (continuous_const.sub continuous_id)).mul
      (dirichletKernel_continuous n)).intervalIntegrable _ _

/-! ### Part 5: Quantitative Fejér Bound & Uniform Convergence Theorem (1904) -/

private lemma periodic_int_mul_aux {f : ℝ → ℝ} (hf_per : Function.Periodic f (2 * Real.pi)) :
    ∀ m : ℤ, ∀ z : ℝ, f (z + (m : ℝ) * (2 * Real.pi)) = f z := by
  intro m
  refine Int.induction_on m (fun z => by simp) ?_ ?_
  · intro n ih z
    have harg : z + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (z + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [harg, hf_per, ih z]
  · intro n ih z
    have harg : (z + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
        z + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hstep := hf_per (z + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    rw [harg] at hstep
    exact hstep.symm.trans (ih z)

private lemma periodic_shift_mem_Icc {f : ℝ → ℝ} (hf_per : Function.Periodic f (2 * Real.pi))
    (x : ℝ) : ∃ y ∈ Set.Icc (-Real.pi) Real.pi, f y = f x := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
  refine ⟨x - (k : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · have hle : (k : ℝ) ≤ (x + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hmul : (k : ℝ) * (2 * Real.pi) ≤ x + Real.pi := (le_div_iff₀ h2pi).mp hle
    linarith
  · have hlt : (x + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : x + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
    have hexp : ((k : ℝ) + 1) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by ring
    linarith
  · have hrewrite : x - (k : ℝ) * (2 * Real.pi) = x + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hrewrite]
    exact periodic_int_mul_aux hf_per (-k) x

private lemma continuous_periodic_bounded {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M := by
  have hne : (Set.Icc (-Real.pi) Real.pi).Nonempty :=
    Set.nonempty_Icc.mpr (by linarith [Real.pi_pos])
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hf_cont.abs.continuousOn
  refine ⟨|f x₀|, abs_nonneg _, fun x => ?_⟩
  obtain ⟨y, hy, hfy⟩ := periodic_shift_mem_Icc hf_per x
  rw [← hfy]
  exact hx₀ hy

private lemma continuous_periodic_uniform_modulus {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧
      ∀ x t : ℝ, |t| ≤ δ → |f (x - t) - f x| ≤ η := by
  have huc := (isCompact_Icc (a := -2 * Real.pi) (b := 2 * Real.pi)).uniformContinuousOn_of_continuous
    hf_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc η hη
  let δ := min (δ₀ / 2) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hδ_lt_pi : δ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨δ, hδ_pos, hδ_lt_pi, fun x t ht => ?_⟩
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
  let y := x - (k : ℝ) * (2 * Real.pi)
  have hy_mem : y ∈ Set.Icc (-Real.pi) Real.pi := by
    constructor
    · have hle : (k : ℝ) ≤ (x + Real.pi) / (2 * Real.pi) := Int.floor_le _
      have hmul : (k : ℝ) * (2 * Real.pi) ≤ x + Real.pi := (le_div_iff₀ h2pi).mp hle
      dsimp only [y]; linarith
    · have hlt : (x + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul : x + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
      have hexp : ((k : ℝ) + 1) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by ring
      dsimp only [y]; linarith
  have hy_big : y ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi) :=
    ⟨by linarith [hy_mem.1, Real.pi_pos], by linarith [hy_mem.2, Real.pi_pos]⟩
  have hyt_big : y - t ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi) := by
    have ht_b := abs_le.mp ht
    exact ⟨by linarith [hy_mem.1, ht_b.2, hδ_lt_pi], by linarith [hy_mem.2, ht_b.1, hδ_lt_pi]⟩
  have hdist : dist (y - t) y < δ₀ := by
    rw [Real.dist_eq]
    have : y - t - y = -t := by ring
    rw [this, abs_neg]
    exact lt_of_le_of_lt ht hδ_lt_δ₀
  have hper_shift : ∀ z : ℝ, f (z - (k : ℝ) * (2 * Real.pi)) = f z := by
    intro z
    have hrw : z - (k : ℝ) * (2 * Real.pi) = z + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hrw]
    exact periodic_int_mul_aux hf_per (-k) z
  have hfy : f y = f x := hper_shift x
  have hfyt : f (y - t) = f (x - t) := by
    have : y - t = (x - t) - (k : ℝ) * (2 * Real.pi) := by dsimp only [y]; ring
    rw [this]
    exact hper_shift (x - t)
  have hclose := hδ₀ (y - t) hyt_big y hy_big hdist
  rw [Real.dist_eq, hfyt, hfy] at hclose
  exact le_of_lt hclose

/-- **Quantitative Fejér Uniform Approximation Bound**:
    If `f` is continuous and `2π`-periodic with `|f(y)| ≤ M` everywhere and
    `|f(y - t) - f(y)| ≤ η` whenever `|t| ≤ δ` (`δ > 0`), then for EVERY `N ≥ 1` and `x : ℝ`:
    `|cesaroFourier f N x - f x| ≤ η + 2 * M * π^2 / (N * δ^2)`. -/
theorem fejer_quantitative_bound {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    {M η δ : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hbound : ∀ y : ℝ, |f y| ≤ M)
    (hmod : ∀ y t : ℝ, |t| ≤ δ → |f (y - t) - f y| ≤ η)
    {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    |cesaroFourier f N x - f x| ≤ η + 2 * M * Real.pi ^ 2 / ((N : ℝ) * δ ^ 2) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [cesaroFourier_eq_fejerConv hf_cont hf_per hN x]
  unfold fejerConv
  -- Rewrite fejerConv - f x as (1 / 2π) ∫ (f(x - t) - f x) * F_N(t) dt
  have hfx_eq : f x = (∫ t in (-Real.pi)..Real.pi, f x * fejerKernel N t) / (2 * Real.pi) := by
    rw [intervalIntegral.integral_const_mul, mul_div_assoc, fejerKernel_integral hN, mul_one]
  have hint1 : IntervalIntegrable (fun t => f (x - t) * fejerKernel N t) MeasureTheory.volume
      (-Real.pi) Real.pi :=
    ((hf_cont.comp (continuous_const.sub continuous_id)).mul (fejerKernel_continuous N)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t => f x * fejerKernel N t) MeasureTheory.volume
      (-Real.pi) Real.pi :=
    (continuous_const.mul (fejerKernel_continuous N)).intervalIntegrable _ _
  have hdiff :
      (∫ t in (-Real.pi)..Real.pi, f (x - t) * fejerKernel N t) / (2 * Real.pi) - f x =
        (∫ t in (-Real.pi)..Real.pi, (f (x - t) - f x) * fejerKernel N t) / (2 * Real.pi) := by
    conv_lhs => rw [hfx_eq]
    rw [← sub_div, ← intervalIntegral.integral_sub hint1 hint2]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [hdiff, abs_div, abs_of_pos h2pi_pos]
  -- Pointwise domination without integral splitting!
  let C : ℝ := 2 * M * Real.pi ^ 2 / ((N : ℝ) * δ ^ 2)
  have hC_nn : 0 ≤ C := by positivity
  have hpt : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      |(f (x - t) - f x) * fejerKernel N t| ≤ η * fejerKernel N t + C := by
    intro t ht
    have hFnn : 0 ≤ fejerKernel N t := fejerKernel_nonneg hN t
    rw [abs_mul, abs_of_nonneg hFnn]
    by_cases htd : |t| ≤ δ
    · have h1 : |f (x - t) - f x| ≤ η := hmod x t htd
      have h2 : |f (x - t) - f x| * fejerKernel N t ≤ η * fejerKernel N t :=
        mul_le_mul_of_nonneg_right h1 hFnn
      linarith
    · push Not at htd
      have htail : fejerKernel N t ≤ Real.pi ^ 2 / ((N : ℝ) * δ ^ 2) :=
        fejerKernel_tail_bound hN hδ ht.1 ht.2 (le_of_lt htd)
      have h2M : |f (x - t) - f x| ≤ 2 * M := by
        calc
          |f (x - t) - f x| ≤ |f (x - t)| + |f x| := abs_sub _ _
          _ ≤ M + M := add_le_add (hbound (x - t)) (hbound x)
          _ = 2 * M := by ring
      have hmul : |f (x - t) - f x| * fejerKernel N t ≤ C := by
        calc
          |f (x - t) - f x| * fejerKernel N t
              ≤ (2 * M) * (Real.pi ^ 2 / ((N : ℝ) * δ ^ 2)) :=
                mul_le_mul h2M htail hFnn (by linarith)
          _ = C := by dsimp only [C]; ring
      have hηF : 0 ≤ η * fejerKernel N t := mul_nonneg hη hFnn
      linarith
  have hint_abs : IntervalIntegrable (fun t => |(f (x - t) - f x) * fejerKernel N t|)
      MeasureTheory.volume (-Real.pi) Real.pi :=
    (((hf_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
      (fejerKernel_continuous N)).abs.intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun t => η * fejerKernel N t + C)
      MeasureTheory.volume (-Real.pi) Real.pi :=
    ((continuous_const.mul (fejerKernel_continuous N)).add continuous_const).intervalIntegrable _ _
  have hstep1 :
      |∫ t in (-Real.pi)..Real.pi, (f (x - t) - f x) * fejerKernel N t| ≤
        ∫ t in (-Real.pi)..Real.pi, |(f (x - t) - f x) * fejerKernel N t| :=
    intervalIntegral.abs_integral_le_integral_abs hle_pi
  have hstep2 :
      ∫ t in (-Real.pi)..Real.pi, |(f (x - t) - f x) * fejerKernel N t| ≤
        ∫ t in (-Real.pi)..Real.pi, (η * fejerKernel N t + C) :=
    intervalIntegral.integral_mono_on hle_pi hint_abs hint_rhs hpt
  have hrhs_val :
      (∫ t in (-Real.pi)..Real.pi, (η * fejerKernel N t + C)) / (2 * Real.pi) = η + C := by
    have hint_ηF : IntervalIntegrable (fun t => η * fejerKernel N t) MeasureTheory.volume
        (-Real.pi) Real.pi :=
      (continuous_const.mul (fejerKernel_continuous N)).intervalIntegrable _ _
    have hadd_int := intervalIntegral.integral_add hint_ηF
      (intervalIntegrable_const (c := C))
    rw [hadd_int, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        add_div, mul_div_assoc, fejerKernel_integral hN, mul_one]
    simp only [smul_eq_mul, sub_neg_eq_add]
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
    rw [h2pi, mul_div_cancel_left₀ _ (ne_of_gt h2pi_pos)]
  calc
    |∫ t in (-Real.pi)..Real.pi, (f (x - t) - f x) * fejerKernel N t| / (2 * Real.pi)
        ≤ (∫ t in (-Real.pi)..Real.pi, (η * fejerKernel N t + C)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right (le_trans hstep1 hstep2) (le_of_lt h2pi_pos)
    _ = η + C := hrhs_val

/-- **Fejér's Uniform Convergence Theorem (1904)**:
    For every continuous `2π`-periodic function `f : ℝ → ℝ` and every `ε > 0`,
    there exists `N₀ ≥ 1` such that for all `N ≥ N₀` and EVERY `x : ℝ`,
    `|cesaroFourier f N x - f x| < ε`. -/
theorem fejer_uniform_convergence {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ x : ℝ, |cesaroFourier f N x - f x| < ε := by
  obtain ⟨M, hM, hbound⟩ := continuous_periodic_bounded hf_cont hf_per
  obtain ⟨δ, hδ_pos, _, hmod⟩ := continuous_periodic_uniform_modulus hf_cont hf_per (by linarith : 0 < ε / 2)
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M * Real.pi ^ 2 / (δ ^ 2 * (ε / 2)))
  refine ⟨max K 1, le_max_right K 1, fun N hN x => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right K 1) hN
  have hN_gt : 2 * M * Real.pi ^ 2 / (δ ^ 2 * (ε / 2)) < (N : ℝ) :=
    lt_of_lt_of_le hK (Nat.cast_le.mpr (le_trans (le_max_left K 1) hN))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have htail_lt : 2 * M * Real.pi ^ 2 / ((N : ℝ) * δ ^ 2) < ε / 2 := by
    rw [div_lt_iff₀ (mul_pos hNpos hδ2_pos)]
    have hmul := (div_lt_iff₀ (mul_pos hδ2_pos (by linarith : 0 < ε / 2))).mp hN_gt
    linarith
  have hq := fejer_quantitative_bound hf_cont hf_per hM (by linarith) hδ_pos hbound hmod hN1 x
  linarith

/-! ### Part 6: Trigonometric Weierstrass Density & Fourier Uniqueness Corollaries -/

/-- **Weierstrass's Trigonometric Polynomial Density Theorem (1885)** (deduced constructively
    from Fejér's Theorem): every continuous `2π`-periodic function `f : ℝ → ℝ` can be uniformly
    approximated within any `ε > 0` by a finite real trigonometric polynomial. -/
theorem trigonometric_polynomial_approximation {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c₀ : ℝ) (a b : ℕ → ℝ),
      ∀ x : ℝ,
        |c₀ + ∑ k ∈ range N, (a k * Real.cos (((k + 1 : ℕ) : ℝ) * x) +
                              b k * Real.sin (((k + 1 : ℕ) : ℝ) * x)) - f x| < ε := by
  obtain ⟨N₀, hN₀_1, hfejer⟩ := fejer_uniform_convergence hf_cont hf_per hε
  have hN₀_ne : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Express cesaroFourier f N₀ x explicitly as a trigonometric polynomial of degree ≤ N₀ - 1!
  let c₀ : ℝ := fourierCos f 0 / 2
  let w : ℕ → ℝ := fun k => (((N₀ - 1 - k : ℕ) : ℝ) / (N₀ : ℝ))
  let a : ℕ → ℝ := fun k => w k * fourierCos f (k + 1)
  let b : ℕ → ℝ := fun k => w k * fourierSin f (k + 1)
  refine ⟨N₀, c₀, a, b, fun x => ?_⟩
  have hpoly :
      c₀ + ∑ k ∈ range N₀, (a k * Real.cos (((k + 1 : ℕ) : ℝ) * x) +
                            b k * Real.sin (((k + 1 : ℕ) : ℝ) * x)) =
        cesaroFourier f N₀ x := by
    let g : ℕ → ℝ := fun k =>
      fourierCos f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * x) +
      fourierSin f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * x)
    -- Double-sum Fubini identity: ∑_{n < N₀} ∑_{k < n} g k = ∑_{k < N₀} (N₀ - 1 - k) * g k
    have hfub : ∀ m : ℕ,
        ∑ n ∈ range m, ∑ k ∈ range n, g k = ∑ k ∈ range m, ((m - 1 - k : ℕ) : ℝ) * g k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hlast : (((m + 1 - 1 - m : ℕ) : ℝ)) * g m = 0 := by simp
        rw [hlast, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hnat : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
        rw [hnat, Nat.cast_add, Nat.cast_one]
        ring
    unfold cesaroFourier fourierPartialSum
    have hrhs_split :
        (∑ n ∈ range N₀, (fourierCos f 0 / 2 + ∑ k ∈ range n, g k)) / (N₀ : ℝ) =
          c₀ + ∑ k ∈ range N₀, (w k * g k) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          hfub N₀, add_div, mul_div_cancel_left₀ _ hN₀_ne, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [w]
      ring
    change c₀ + ∑ k ∈ range N₀, (a k * Real.cos (((k + 1 : ℕ) : ℝ) * x) +
      b k * Real.sin (((k + 1 : ℕ) : ℝ) * x)) =
      (∑ n ∈ range N₀, (fourierCos f 0 / 2 + ∑ k ∈ range n, g k)) / (N₀ : ℝ)
    rw [hrhs_split]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [a, b, w, g]
    ring
  rw [hpoly]
  exact hfejer N₀ le_rfl x

/-- **Uniqueness of Fourier Series for Continuous `2π`-Periodic Functions**:
    If `f : ℝ → ℝ` is continuous, `2π`-periodic, and all its real Fourier coefficients vanish
    (`fourierCos f k = 0` and `fourierSin f k = 0` for all `k`), then `f = 0` everywhere. -/
theorem fourier_coefficients_zero_imp_eq_zero {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hcos : ∀ k : ℕ, fourierCos f k = 0) (hsin : ∀ k : ℕ, fourierSin f k = 0) :
    ∀ x : ℝ, f x = 0 := by
  intro x
  by_contra hne
  have hpos : 0 < |f x| := abs_pos.mpr hne
  obtain ⟨N₀, hN₀_1, hfejer⟩ := fejer_uniform_convergence hf_cont hf_per hpos
  have hces0 : cesaroFourier f N₀ x = 0 := by
    unfold cesaroFourier fourierPartialSum
    simp [hcos, hsin]
  have hlt := hfejer N₀ le_rfl x
  rw [hces0, zero_sub, abs_neg] at hlt
  exact lt_irrefl _ hlt

end FejerFourier
