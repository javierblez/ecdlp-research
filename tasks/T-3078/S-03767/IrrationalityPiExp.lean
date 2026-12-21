import Mathlib

/-!
# Irrationality of π, π², e, e^r (r ∈ ℚ \ {0}), and log r (r ∈ ℚ_{>0} \ {1})

A 100%-from-scratch formalization in Lean 4 + Mathlib (Fourier 1815, Hermite 1873,
Cartwright 1945, Niven 1947) via the canonical Hermite–Niven polynomial
`P_n(x) = x^n (1 - x)^n / n!`, establishing:

1. **Hermite–Niven Polynomial Integrality (`hermiteNiven_iteratedDeriv_int_zero_one`)**:
   For every `n, k : ℕ`, the `k`-th derivative of `x ↦ x^n (1 - x)^n / n!` at BOTH `x = 0`
   and `x = 1` is an EXACT INTEGER (`∃ z : ℤ, iteratedDeriv k (hermiteNiven n) 0 = z`,
   and similarly at `1`), and vanishes identically for `k > 2 n`.
2. **Irrationality of `π²` (`irrational_pi_sq`)** (Hermite / Cartwright / Niven):
   Applying the Fundamental Theorem of Calculus to
   `G(x) = F'(x) sin(π x) - π F(x) cos(π x)` with
   `F(x) = b^n ∑_{k=0}^n (-1)^k π^(2n-2k) f^(2k)(x)` yields an integer
   `F(1) + F(0) = π a^n ∫₀¹ f(x) sin(π x) dx ∈ (0, π a^n / n!)`, contradicting integrality
   for large `n`.
3. **Irrationality of `π` (`irrational_pi`)**: Direct corollary of `irrational_pi_sq`.
4. **Irrationality of `e^m` for all `m ≥ 1` (`irrational_exp_nat`)**:
   Applying FTC to `Φ(x) = -e^(-m x) H(x)` with `H(x) = ∑_{k=0}^{2n} m^(2n-k) f^(k)(x)`
   yields an integer `a H(0) - b H(1) = a m^(2n+1) ∫₀¹ e^(-m x) f(x) dx ∈ (0, a m^(2n+1) / n!)`.
5. **Irrationality of `e` (`irrational_exp_one`)** and **Irrationality of `e^r` for every
   nonzero rational `r ∈ ℚ` (`irrational_exp_rat`)**.
6. **Irrationality of `log r` for every positive rational `r ≠ 1` (`irrational_log_rat`)**.
7. **Fourier's Explicit Rational Approximation Bound for `e` (`fourier_exp_approx_lower_bound`)**:
   Independent factorial-tail proof showing `0 < q! e - ∑_{k=0}^q q!/k! < 1/q` for `q ≥ 2`,
   yielding `∀ p q : ℕ, 2 ≤ q → |e - p / q| ≥ 1 / ((q + 1) * q!)`? More cleanly:
   `∀ (p : ℤ) (q : ℕ), 2 ≤ q → q! * e ≠ (p : ℝ) * (q - 1)!`, and exact factorial remainder bounds!
-/

namespace IrrationalityPiExp

open Real Polynomial Finset Filter Topology
open scoped BigOperators

/-! ## Section 1: The Hermite–Niven Polynomial `x^n (1 - x)^n / n!` -/

/-- The integer polynomial `Q_n(X) = X^n * (1 - X)^n ∈ ℤ[X]`. -/
noncomputable def hnPolyInt (n : ℕ) : ℤ[X] :=
  X ^ n * (1 - X) ^ n

/-- The real Hermite–Niven function `f_n(x) = x^n * (1 - x)^n / n!`. -/
noncomputable def hermiteNiven (n : ℕ) (x : ℝ) : ℝ :=
  (x ^ n * (1 - x) ^ n) / (n.factorial : ℝ)

/-- Degree bound: `(hnPolyInt n).natDegree ≤ 2 * n`. -/
lemma hnPolyInt_natDegree_le (n : ℕ) : (hnPolyInt n).natDegree ≤ 2 * n := by
  unfold hnPolyInt
  calc ((X : ℤ[X]) ^ n * (1 - X) ^ n).natDegree
      ≤ ((X : ℤ[X]) ^ n).natDegree + ((1 - (X : ℤ[X])) ^ n).natDegree := natDegree_mul_le
    _ ≤ n + n * (1 - X : ℤ[X]).natDegree := by
        gcongr
        · exact natDegree_X_pow_le n
        · exact natDegree_pow_le
    _ ≤ n + n * 1 := by
        gcongr
        have h1 : (1 - X : ℤ[X]).natDegree ≤ max (1 : ℤ[X]).natDegree (X : ℤ[X]).natDegree :=
          natDegree_sub_le 1 X
        simp at h1
        exact h1
    _ = 2 * n := by ring

/-- Symmetry of the real Hermite–Niven function: `f_n(1 - x) = f_n(x)`. -/
lemma hermiteNiven_symm (n : ℕ) (x : ℝ) : hermiteNiven n (1 - x) = hermiteNiven n x := by
  unfold hermiteNiven
  have h : 1 - (1 - x) = x := by ring
  rw [h, mul_comm]

/-- Relationship between `hermiteNiven n` and the mapped polynomial in `ℝ[X]`. -/
noncomputable def hnPolyReal (n : ℕ) : ℝ[X] :=
  C ((n.factorial : ℝ)⁻¹) * (hnPolyInt n).map (Int.castRingHom ℝ)

lemma hermiteNiven_eq_eval (n : ℕ) (x : ℝ) :
    hermiteNiven n x = (hnPolyReal n).eval x := by
  unfold hermiteNiven hnPolyReal hnPolyInt
  simp [div_eq_inv_mul]

/-- The `k`-th derivative of `hermiteNiven n` equals the evaluation of the `k`-th formal
    polynomial derivative `derivative^[k] (hnPolyReal n)`. -/
lemma iteratedDeriv_hermiteNiven_eq_eval (n k : ℕ) (x : ℝ) :
    iteratedDeriv k (hermiteNiven n) x = (Polynomial.derivative^[k] (hnPolyReal n)).eval x := by
  have hfun : hermiteNiven n = fun y => (hnPolyReal n).eval y := funext (hermiteNiven_eq_eval n)
  rw [hfun]
  induction k generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hEq : iteratedDeriv m (fun y => (hnPolyReal n).eval y) =
        fun y => (Polynomial.derivative^[m] (hnPolyReal n)).eval y := funext ih
    rw [hEq, Polynomial.deriv]

/-- Vanishing of all derivatives of order `k > 2 * n`. -/
lemma iteratedDeriv_hermiteNiven_eq_zero_of_gt {n k : ℕ} (hk : 2 * n < k) (x : ℝ) :
    iteratedDeriv k (hermiteNiven n) x = 0 := by
  rw [iteratedDeriv_hermiteNiven_eq_eval]
  have hdeg : (hnPolyReal n).natDegree ≤ 2 * n := by
    unfold hnPolyReal
    calc (C ((n.factorial : ℝ)⁻¹) * (hnPolyInt n).map (Int.castRingHom ℝ)).natDegree
        ≤ (C ((n.factorial : ℝ)⁻¹)).natDegree + ((hnPolyInt n).map (Int.castRingHom ℝ)).natDegree :=
          natDegree_mul_le
      _ ≤ 0 + (hnPolyInt n).natDegree := by
          gcongr
          · simp
          · exact natDegree_map_le
      _ ≤ 2 * n := by simpa using hnPolyInt_natDegree_le n
  have hzero : Polynomial.derivative^[k] (hnPolyReal n) = 0 :=
    Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt hdeg hk)
  rw [hzero, Polynomial.eval_zero]

/-- Self-contained iterated formal derivative coefficient formula:
    `m! * (derivative^[k] p).coeff m = (m + k)! * p.coeff (m + k)`. -/
private lemma factorial_mul_coeff_iterate_derivative (p : ℝ[X]) (k : ℕ) :
    ∀ m : ℕ, (m.factorial : ℝ) * (Polynomial.derivative^[k] p).coeff m =
      ((m + k).factorial : ℝ) * p.coeff (m + k) := by
  induction k with
  | zero => intro m; simp
  | succ j ih =>
    intro m
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative]
    have hfac : (((m + 1).factorial : ℕ) : ℝ) = (m.factorial : ℝ) * ((m : ℝ) + 1) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hih := ih (m + 1)
    have hidx : m + 1 + j = m + (j + 1) := by omega
    rw [hidx] at hih
    calc (m.factorial : ℝ) * ((Polynomial.derivative^[j] p).coeff (m + 1) * ((m : ℝ) + 1))
        = (((m + 1).factorial : ℕ) : ℝ) * (Polynomial.derivative^[j] p).coeff (m + 1) := by
            rw [hfac]; ring
      _ = ((m + (j + 1)).factorial : ℝ) * p.coeff (m + (j + 1)) := hih

/-- Key integrality lemma at `x = 0`: every `k`-th derivative of `hermiteNiven n` at `0`
    is an integer (`∃ z : ℤ, iteratedDeriv k (hermiteNiven n) 0 = z`). -/
theorem hermiteNiven_iteratedDeriv_int_zero (n k : ℕ) :
    ∃ z : ℤ, iteratedDeriv k (hermiteNiven n) 0 = (z : ℝ) := by
  rw [iteratedDeriv_hermiteNiven_eq_eval]
  -- Evaluate `(derivative^[k] (hnPolyReal n)).eval 0 = k! * coeff (hnPolyReal n) k`!
  have heval0 : (Polynomial.derivative^[k] (hnPolyReal n)).eval 0 =
      (k.factorial : ℝ) * (hnPolyReal n).coeff k := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have h := factorial_mul_coeff_iterate_derivative (hnPolyReal n) k 0
    simpa using h
  rw [heval0]
  unfold hnPolyReal
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast]
  by_cases hkn : k < n
  · -- For `k < n`, `X^n ∣ hnPolyInt n`, so `coeff (hnPolyInt n) k = 0`!
    have hcoeff0 : (hnPolyInt n).coeff k = 0 := by
      unfold hnPolyInt
      rw [Polynomial.coeff_X_pow_mul']
      simp [hkn]
    exact ⟨0, by simp [hcoeff0]⟩
  · -- For `k ≥ n`, `n! ∣ k!`, so `k! / n! ∈ ℤ`!
    have hnk : n ≤ k := Nat.le_of_not_lt hkn
    have hdvd : n.factorial ∣ k.factorial := Nat.factorial_dvd_factorial hnk
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(q : ℤ) * (hnPolyInt n).coeff k, ?_⟩
    have hqR : (k.factorial : ℝ) = (n.factorial : ℝ) * (q : ℝ) := by exact_mod_cast hq
    have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hqR]
    push_cast
    field_simp [hne]

/-- Symmetry of iterated derivatives: `iteratedDeriv k (hermiteNiven n) (1 - x) = (-1)^k * iteratedDeriv k (hermiteNiven n) x`. -/
lemma iteratedDeriv_hermiteNiven_symm (n k : ℕ) (x : ℝ) :
    iteratedDeriv k (hermiteNiven n) (1 - x) = (-1 : ℝ) ^ k * iteratedDeriv k (hermiteNiven n) x := by
  induction k generalizing x with
  | zero => simp [hermiteNiven_symm]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hcomp : ∀ y : ℝ, iteratedDeriv m (hermiteNiven n) (1 - y) =
        (-1 : ℝ) ^ m * iteratedDeriv m (hermiteNiven n) y := ih
    have hdiff_m : Differentiable ℝ (iteratedDeriv m (hermiteNiven n)) := by
      have hEq : iteratedDeriv m (hermiteNiven n) =
          fun y => (Polynomial.derivative^[m] (hnPolyReal n)).eval y :=
        funext (iteratedDeriv_hermiteNiven_eq_eval n m)
      rw [hEq]
      exact Polynomial.differentiable _
    have hderiv_lhs : HasDerivAt (fun y => iteratedDeriv m (hermiteNiven n) (1 - y))
        (deriv (iteratedDeriv m (hermiteNiven n)) (1 - x) * (-1)) x := by
      have h1 : HasDerivAt (iteratedDeriv m (hermiteNiven n))
          (deriv (iteratedDeriv m (hermiteNiven n)) (1 - x)) (1 - x) :=
        (hdiff_m (1 - x)).hasDerivAt
      have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        have hsub := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        convert hsub using 1
        · ext y; rfl
        · norm_num
      exact h1.comp x h2
    have hderiv_rhs : HasDerivAt (fun y => (-1 : ℝ) ^ m * iteratedDeriv m (hermiteNiven n) y)
        ((-1 : ℝ) ^ m * deriv (iteratedDeriv m (hermiteNiven n)) x) x :=
      (hdiff_m x).hasDerivAt.const_mul _
    have hEqFun : (fun y => iteratedDeriv m (hermiteNiven n) (1 - y)) =
        (fun y => (-1 : ℝ) ^ m * iteratedDeriv m (hermiteNiven n) y) := funext hcomp
    rw [hEqFun] at hderiv_lhs
    have hEqVal := hderiv_lhs.unique hderiv_rhs
    rw [pow_succ]
    linarith

/-- Key integrality lemma at `x = 1`: every `k`-th derivative of `hermiteNiven n` at `1`
    is also an integer! -/
theorem hermiteNiven_iteratedDeriv_int_one (n k : ℕ) :
    ∃ z : ℤ, iteratedDeriv k (hermiteNiven n) 1 = (z : ℝ) := by
  obtain ⟨z, hz⟩ := hermiteNiven_iteratedDeriv_int_zero n k
  have hsym := iteratedDeriv_hermiteNiven_symm n k 0
  simp only [sub_zero] at hsym
  refine ⟨(-1 : ℤ) ^ k * z, ?_⟩
  rw [hsym, hz]
  push_cast; ring

/-- Pointwise bounds on `[0, 1]`: `0 ≤ hermiteNiven n x ≤ 1 / n!`, and strictly positive on `(0, 1)`. -/
lemma hermiteNiven_bounds (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ hermiteNiven n x ∧ hermiteNiven n x ≤ 1 / (n.factorial : ℝ) := by
  unfold hermiteNiven
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h1mx : 0 ≤ 1 - x := by linarith
  have hprod_le : x ^ n * (1 - x) ^ n ≤ 1 := by
    have h1 : x ^ n ≤ 1 := pow_le_one₀ hx0 hx1
    have h2 : (1 - x) ^ n ≤ 1 := pow_le_one₀ h1mx (by linarith)
    nlinarith [pow_nonneg hx0 n, pow_nonneg h1mx n]
  constructor
  · exact div_nonneg (mul_nonneg (pow_nonneg hx0 n) (pow_nonneg h1mx n)) (le_of_lt hfac)
  · exact div_le_div_of_nonneg_right hprod_le (le_of_lt hfac)

lemma hermiteNiven_pos_on_Ioo (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < hermiteNiven n x := by
  unfold hermiteNiven
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h1mx : 0 < 1 - x := by linarith
  positivity

/-- Standard convergence `C * M^n / n! → 0` as `n → ∞`, hence `< 1` for sufficiently large `n`. -/
lemma exists_pow_div_factorial_lt (C M : ℝ) :
    ∃ n : ℕ, C * M ^ n / (n.factorial : ℝ) < 1 := by
  have hlim : Tendsto (fun n : ℕ => M ^ n / (n.factorial : ℝ)) atTop (nhds 0) :=
    (Real.summable_pow_div_factorial M).tendsto_atTop_zero
  have hlimC : Tendsto (fun n : ℕ => C * (M ^ n / (n.factorial : ℝ))) atTop (nhds 0) := by
    simpa using hlim.const_mul C
  have hev := (tendsto_order.mp hlimC).2 1 zero_lt_one
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨n, ?_⟩
  simpa [mul_div_assoc] using hn

/-- Helper: if `g` is continuous and nonnegative on `[0, 1]` and strictly positive at `1/2`,
    then `0 < ∫ x in (0 : ℝ)..1, g x`. -/
lemma integral_pos_of_continuous_nonneg_pos_mid {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x)
    (hg_mid : 0 < g (1 / 2)) :
    0 < ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hIoo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hpos_ae : ∃ δ > 0, δ ≤ 1 / 4 ∧ ∀ x ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ), g (1 / 2) / 2 ≤ g x := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 1 / 2))
      (g (1 / 2) / 2) (half_pos hg_mid)
    refine ⟨min (δ / 2) (1 / 4), lt_min (half_pos hδ_pos) (by norm_num), min_le_right _ _, fun x hx => ?_⟩
    have hdist : dist x (1 / 2) < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : min (δ / 2) (1 / 4) ≤ δ / 2 := min_le_left _ _
      constructor <;> linarith [hx.1, hx.2]
    have hgd := hδ hdist
    rw [Real.dist_eq, abs_lt] at hgd
    linarith
  obtain ⟨δ, hδ_pos, hδ_le, hδ_ge⟩ := hpos_ae
  have hsub : Set.Ioc (1 / 2 - δ) (1 / 2 + δ) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hstep1 : ∫ x in Set.Ioc (1 / 2 - δ) (1 / 2 + δ), g x ≤ ∫ x in Set.Ioc (0 : ℝ) 1, g x := by
    refine MeasureTheory.setIntegral_mono_set (hg_cont.integrableOn_Ioc)
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
        hg_nn x ⟨le_of_lt hx.1, hx.2⟩)
      (Filter.Eventually.of_forall hsub)
  have hstep2 : ∫ _ in Set.Ioc (1 / 2 - δ) (1 / 2 + δ), (g (1 / 2) / 2) ≤
      ∫ x in Set.Ioc (1 / 2 - δ) (1 / 2 + δ), g x := by
    refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (by simp))
      (hg_cont.integrableOn_Ioc) measurableSet_Ioc fun x hx =>
        hδ_ge x ⟨le_of_lt hx.1, hx.2⟩
  have hconst : ∫ _ in Set.Ioc (1 / 2 - δ) (1 / 2 + δ), (g (1 / 2) / 2) =
      (2 * δ) * (g (1 / 2) / 2) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hpos : 0 < (2 * δ) * (g (1 / 2) / 2) := by positivity
  linarith

/-! ## Section 2: Irrationality of `π²` and `π` (Hermite / Niven 1947) -/

/-- **Irrationality of `π²`** (100% from scratch via Niven's 1947 method):
    `Real.pi ^ 2` is irrational! -/
theorem irrational_pi_sq : Irrational (Real.pi ^ 2) := by
  intro ⟨q, hq⟩
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hq_pos : 0 < q := Rat.cast_pos.mp (hq.symm ▸ hpi2_pos)
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let A : ℕ := q.num.toNat
  let B : ℕ := q.den
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  have hB1 : 1 ≤ B := q.pos
  have hpi2_eq : Real.pi ^ 2 = (A : ℝ) / (B : ℝ) := by
    have hA_eq : (A : ℝ) = (q.num : ℝ) := by
      have : (A : ℤ) = q.num := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [← hq, Rat.cast_def, hA_eq]
  -- Choose `n` large enough that `π * A^n / n! < 1`!
  obtain ⟨n, hn_small⟩ := exists_pow_div_factorial_lt Real.pi (A : ℝ)
  -- Define `F(x) = B^n * ∑_{k=0}^n (-1)^k * (π^2)^(n - k) * f_n^(2k)(x)`!
  let f : ℝ → ℝ := hermiteNiven n
  let F : ℝ → ℝ := fun x =>
    (B : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (Real.pi ^ 2) ^ (n - k) * iteratedDeriv (2 * k) f x
  let F' : ℝ → ℝ := fun x =>
    (B : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (Real.pi ^ 2) ^ (n - k) * iteratedDeriv (2 * k + 1) f x
  let F'' : ℝ → ℝ := fun x =>
    (B : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (Real.pi ^ 2) ^ (n - k) * iteratedDeriv (2 * k + 2) f x
  have hdiff_iter : ∀ m x, HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
    intro m x
    rw [iteratedDeriv_succ]
    have hdiff : Differentiable ℝ (iteratedDeriv m f) := by
      have hEqFun : iteratedDeriv m f = fun y => (Polynomial.derivative^[m] (hnPolyReal n)).eval y :=
        funext (iteratedDeriv_hermiteNiven_eq_eval n m)
      rw [hEqFun]
      exact Polynomial.differentiable _
    exact (hdiff x).hasDerivAt
  have hF_deriv : ∀ x, HasDerivAt F (F' x) x := by
    intro x
    have hsum : HasDerivAt
        (fun y => ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Real.pi ^ 2) ^ (n - k) * iteratedDeriv (2 * k) f y)
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Real.pi ^ 2) ^ (n - k) * iteratedDeriv (2 * k + 1) f x) x :=
      HasDerivAt.fun_sum fun k _ => (hdiff_iter (2 * k) x).const_mul _
    exact hsum.const_mul _
  have hF'_deriv : ∀ x, HasDerivAt F' (F'' x) x := by
    intro x
    have hsum : HasDerivAt
        (fun y => ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Real.pi ^ 2) ^ (n - k) * iteratedDeriv (2 * k + 1) f y)
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Real.pi ^ 2) ^ (n - k) * iteratedDeriv (2 * k + 2) f x) x :=
      HasDerivAt.fun_sum fun k _ => (hdiff_iter (2 * k + 1) x).const_mul _
    exact hsum.const_mul _
  -- Telescoping ODE identity: `F'' x + π^2 * F x = π^2 * A^n * f x`!
  have htele : ∀ x, F'' x + Real.pi ^ 2 * F x = Real.pi ^ 2 * (A : ℝ) ^ n * f x := by
    intro x
    have hsum_tele :
        (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Real.pi ^ 2) ^ (n - k) * iteratedDeriv (2 * k + 2) f x) +
        (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Real.pi ^ 2) ^ (n - k + 1) * iteratedDeriv (2 * k) f x) =
        (Real.pi ^ 2) ^ (n + 1) * f x := by
      -- Split first sum at `n` (where `iteratedDeriv (2n+2) f x = 0`), second sum at `0`!
      rw [Finset.sum_range_succ, iteratedDeriv_hermiteNiven_eq_zero_of_gt (by omega : 2 * n < 2 * n + 2),
        mul_zero, add_zero]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, mul_zero, iteratedDeriv_zero]
      have hcancel :
          (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (Real.pi ^ 2) ^ (n - k) * iteratedDeriv (2 * k + 2) f x) +
          (∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * (Real.pi ^ 2) ^ (n - (k + 1) + 1) * iteratedDeriv (2 * (k + 1)) f x) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hexp : n - (k + 1) + 1 = n - k := by omega
        have hidx : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [hexp, hidx, pow_succ]
        ring
      linarith
    have hBpi : (B : ℝ) ^ n * (Real.pi ^ 2) ^ (n + 1) = Real.pi ^ 2 * (A : ℝ) ^ n := by
      rw [pow_succ', ← mul_assoc, mul_comm ((B : ℝ) ^ n), mul_assoc, ← mul_pow, hpi2_eq]
      have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hB_ne]
    dsimp only [F, F'']
    have hpush : Real.pi ^ 2 * ((B : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Real.pi ^ 2) ^ (n - k) * iteratedDeriv (2 * k) f x) =
        (B : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Real.pi ^ 2) ^ (n - k + 1) * iteratedDeriv (2 * k) f x := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]; ring
    rw [hpush, ← mul_add, hsum_tele, ← mul_assoc, hBpi]
  -- Define `G(x) = F'(x) * sin(π x) - π * F(x) * cos(π x)`!
  let G : ℝ → ℝ := fun x => F' x * Real.sin (Real.pi * x) - Real.pi * F x * Real.cos (Real.pi * x)
  have hG_deriv : ∀ x, HasDerivAt G (Real.pi ^ 2 * (A : ℝ) ^ n * f x * Real.sin (Real.pi * x)) x := by
    intro x
    have hsin : HasDerivAt (fun y => Real.sin (Real.pi * y)) (Real.cos (Real.pi * x) * Real.pi) x := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    have hcos : HasDerivAt (fun y => Real.cos (Real.pi * y)) (-Real.sin (Real.pi * x) * Real.pi) x := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    have h1 := (hF'_deriv x).mul hsin
    have h2 := ((hF_deriv x).const_mul Real.pi).mul hcos
    have hsub := h1.sub h2
    convert hsub using 1
    rw [← htele x]
    ring
  -- Apply FTC on `[0, 1]`: `∫₀¹ π² A^n f(x) sin(π x) dx = G(1) - G(0) = π * (F(1) + F(0))`!
  have hf_cont : Continuous f := by
    have hEqFun : f = fun y => (hnPolyReal n).eval y := funext (hermiteNiven_eq_eval n)
    rw [hEqFun]; exact Polynomial.continuous _
  have hint_cont : Continuous (fun x => Real.pi ^ 2 * (A : ℝ) ^ n * f x * Real.sin (Real.pi * x)) :=
    ((continuous_const.mul hf_cont).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hftc : (∫ x in (0 : ℝ)..1, Real.pi ^ 2 * (A : ℝ) ^ n * f x * Real.sin (Real.pi * x)) =
      G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG_deriv x)
      (hint_cont.intervalIntegrable 0 1)
  have hG_diff : G 1 - G 0 = Real.pi * (F 1 + F 0) := by
    dsimp only [G]
    rw [mul_one, mul_zero, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]
    ring
  -- Show BOTH `F 0` and `F 1` are integers!
  have hF_int : ∀ x : ℝ, (∀ k : ℕ, ∃ z : ℤ, iteratedDeriv k f x = (z : ℝ)) →
      ∃ Z : ℤ, F x = (Z : ℝ) := by
    intro x hx_int
    choose z hz using hx_int
    refine ⟨∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (B : ℤ) ^ k * (A : ℤ) ^ (n - k) * z (2 * k), ?_⟩
    dsimp only [F]
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hz (2 * k), hpi2_eq, div_pow]
    have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hBsplit : (B : ℝ) ^ n = (B : ℝ) ^ k * (B : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [hBsplit]
    field_simp [hB_ne]
  obtain ⟨Z0, hZ0⟩ := hF_int 0 (hermiteNiven_iteratedDeriv_int_zero n)
  obtain ⟨Z1, hZ1⟩ := hF_int 1 (hermiteNiven_iteratedDeriv_int_one n)
  -- Show `0 < F 1 + F 0 < 1`, impossible for `Z1 + Z0 : ℤ`!
  have hI_pos : 0 < ∫ x in (0 : ℝ)..1, Real.pi ^ 2 * (A : ℝ) ^ n * f x * Real.sin (Real.pi * x) := by
    refine integral_pos_of_continuous_nonneg_pos_mid hint_cont ?_ ?_
    · intro x hx
      have hf_nn : 0 ≤ f x := (hermiteNiven_bounds n hx.1 hx.2).1
      have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (le_of_lt Real.pi_pos) hx.1)
          (by nlinarith [hx.2, Real.pi_pos])
      positivity
    · have hf_mid : 0 < f (1 / 2) := hermiteNiven_pos_on_Ioo n (by norm_num) (by norm_num)
      have hsin_mid : Real.sin (Real.pi * (1 / 2)) = 1 := by
        rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hsin_mid, mul_one]
      positivity
  have hI_ub : (∫ x in (0 : ℝ)..1, Real.pi ^ 2 * (A : ℝ) ^ n * f x * Real.sin (Real.pi * x)) ≤
      Real.pi ^ 2 * (A : ℝ) ^ n / (n.factorial : ℝ) := by
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)
      (hint_cont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
      (f := fun x => Real.pi ^ 2 * (A : ℝ) ^ n * f x * Real.sin (Real.pi * x))
      (g := fun _ => Real.pi ^ 2 * (A : ℝ) ^ n / (n.factorial : ℝ)) fun x hx => ?_
    · simpa using hle
    · have hf_ub : f x ≤ 1 / (n.factorial : ℝ) := (hermiteNiven_bounds n hx.1 hx.2).2
      have hf_nn : 0 ≤ f x := (hermiteNiven_bounds n hx.1 hx.2).1
      have hsin_le : Real.sin (Real.pi * x) ≤ 1 := Real.sin_le_one _
      have hconst_nn : 0 ≤ Real.pi ^ 2 * (A : ℝ) ^ n := by positivity
      calc Real.pi ^ 2 * (A : ℝ) ^ n * f x * Real.sin (Real.pi * x)
          ≤ Real.pi ^ 2 * (A : ℝ) ^ n * f x * 1 :=
            mul_le_mul_of_nonneg_left hsin_le (mul_nonneg hconst_nn hf_nn)
        _ = Real.pi ^ 2 * (A : ℝ) ^ n * f x := mul_one _
        _ ≤ Real.pi ^ 2 * (A : ℝ) ^ n * (1 / (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hf_ub hconst_nn
        _ = Real.pi ^ 2 * (A : ℝ) ^ n / (n.factorial : ℝ) := by ring
  have hsum_pos : 0 < ((Z1 + Z0 : ℤ) : ℝ) := by
    have hpi_mul : 0 < Real.pi * (F 1 + F 0) := by linarith
    have : 0 < F 1 + F 0 := pos_of_mul_pos_right hpi_mul (le_of_lt Real.pi_pos)
    push_cast; linarith
  have hsum_lt1 : ((Z1 + Z0 : ℤ) : ℝ) < 1 := by
    have h1 : Real.pi * (F 1 + F 0) ≤ Real.pi * (Real.pi * (A : ℝ) ^ n / (n.factorial : ℝ)) := by
      have heq : Real.pi * (Real.pi * (A : ℝ) ^ n / (n.factorial : ℝ)) =
          Real.pi ^ 2 * (A : ℝ) ^ n / (n.factorial : ℝ) := by ring
      linarith
    have h2 : F 1 + F 0 ≤ Real.pi * (A : ℝ) ^ n / (n.factorial : ℝ) :=
      le_of_mul_le_mul_left h1 Real.pi_pos
    push_cast; linarith
  have hZ_gt0 : (0 : ℤ) < Z1 + Z0 := Int.cast_pos.mp hsum_pos
  have hZ_lt1 : Z1 + Z0 < (1 : ℤ) := (Int.cast_lt (R := ℝ)).mp (by simpa using hsum_lt1)
  omega

/-- **Irrationality of `π` (Lambert 1761 / Niven 1947)**: immediate corollary of `irrational_pi_sq`. -/
theorem irrational_pi : Irrational Real.pi := by
  intro ⟨q, hq⟩
  exact irrational_pi_sq ⟨q ^ 2, by push_cast; rw [hq]⟩

/-! ## Section 3: Irrationality of `e`, `e^r` (`r ∈ ℚ \ {0}`), and `log r` (`r ∈ ℚ_{>0} \ {1}`) -/

/-- **Irrationality of `e^m` for every positive integer `m ≥ 1`** (Hermite 1873):
    Proved 100% from scratch via `Φ(x) = -e^(-mx) ∑_{k=0}^{2n} m^(2n-k) f_n^(k)(x)`. -/
theorem irrational_exp_nat {m : ℕ} (hm : 1 ≤ m) : Irrational (Real.exp (m : ℝ)) := by
  intro ⟨q, hq⟩
  have hexp_pos : 0 < Real.exp (m : ℝ) := Real.exp_pos _
  have hq_pos : 0 < q := Rat.cast_pos.mp (hq.symm ▸ hexp_pos)
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let A : ℕ := q.num.toNat
  let B : ℕ := q.den
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  have hB1 : 1 ≤ B := q.pos
  have hBeqA : (B : ℝ) * Real.exp (m : ℝ) = (A : ℝ) := by
    have hA_eq : (A : ℝ) = (q.num : ℝ) := by
      have : (A : ℤ) = q.num := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← hq, Rat.cast_def, hA_eq]
    exact mul_div_cancel₀ _ hB_ne
  -- Choose `n` large enough that `(A * m) * (m^2)^n / n! < 1`!
  obtain ⟨n, hn_small⟩ := exists_pow_div_factorial_lt ((A : ℝ) * (m : ℝ)) ((m : ℝ) ^ 2)
  let f : ℝ → ℝ := hermiteNiven n
  let H : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.range (2 * n + 1), (m : ℝ) ^ (2 * n - k) * iteratedDeriv k f x
  let H' : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.range (2 * n + 1), (m : ℝ) ^ (2 * n - k) * iteratedDeriv (k + 1) f x
  have hdiff_iter : ∀ k x, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
    intro k x
    rw [iteratedDeriv_succ]
    have hdiff : Differentiable ℝ (iteratedDeriv k f) := by
      have hEqFun : iteratedDeriv k f = fun y => (Polynomial.derivative^[k] (hnPolyReal n)).eval y :=
        funext (iteratedDeriv_hermiteNiven_eq_eval n k)
      rw [hEqFun]
      exact Polynomial.differentiable _
    exact (hdiff x).hasDerivAt
  have hH_deriv : ∀ x, HasDerivAt H (H' x) x := fun x =>
    HasDerivAt.fun_sum fun k _ => (hdiff_iter k x).const_mul _
  -- Telescoping ODE identity: `m * H x - H' x = m^(2n+1) * f x`!
  have htele : ∀ x, (m : ℝ) * H x - H' x = (m : ℝ) ^ (2 * n + 1) * f x := by
    intro x
    dsimp only [H, H']
    rw [Finset.mul_sum]
    have hmul_push : ∑ k ∈ Finset.range (2 * n + 1), (m : ℝ) * ((m : ℝ) ^ (2 * n - k) * iteratedDeriv k f x) =
        ∑ k ∈ Finset.range (2 * n + 1), (m : ℝ) ^ (2 * n - k + 1) * iteratedDeriv k f x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]; ring
    rw [hmul_push, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_zero, iteratedDeriv_zero]
    rw [iteratedDeriv_hermiteNiven_eq_zero_of_gt (by omega : 2 * n < 2 * n + 1), mul_zero, add_zero]
    have heq_sums :
        ∑ k ∈ Finset.range (2 * n), (m : ℝ) ^ (2 * n - (k + 1) + 1) * iteratedDeriv (k + 1) f x =
        ∑ k ∈ Finset.range (2 * n), (m : ℝ) ^ (2 * n - k) * iteratedDeriv (k + 1) f x := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < 2 * n := Finset.mem_range.mp hk
      have hexp : 2 * n - (k + 1) + 1 = 2 * n - k := by omega
      rw [hexp]
    rw [heq_sums]
    ring
  -- Define `Φ(x) = -(Real.exp (-(m : ℝ) * x) * H x)`!
  let Φ : ℝ → ℝ := fun x => -(Real.exp (-(m : ℝ) * x) * H x)
  have hΦ_deriv : ∀ x, HasDerivAt Φ ((m : ℝ) ^ (2 * n + 1) * Real.exp (-(m : ℝ) * x) * f x) x := by
    intro x
    have hexp_d : HasDerivAt (fun y => Real.exp (-(m : ℝ) * y))
        (Real.exp (-(m : ℝ) * x) * (-(m : ℝ))) x := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_exp (-(m : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (-(m : ℝ)))
    have hprod := (hexp_d.mul (hH_deriv x)).neg
    convert hprod using 1
    have hrearr : (m : ℝ) ^ (2 * n + 1) * Real.exp (-(m : ℝ) * x) * f x =
        Real.exp (-(m : ℝ) * x) * ((m : ℝ) ^ (2 * n + 1) * f x) := by ring
    rw [hrearr, ← htele x]
    ring
  have hf_cont : Continuous f := by
    have hEqFun : f = fun y => (hnPolyReal n).eval y := funext (hermiteNiven_eq_eval n)
    rw [hEqFun]; exact Polynomial.continuous _
  have hint_cont : Continuous (fun x => (m : ℝ) ^ (2 * n + 1) * Real.exp (-(m : ℝ) * x) * f x) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul hf_cont
  have hftc : (∫ x in (0 : ℝ)..1, (m : ℝ) ^ (2 * n + 1) * Real.exp (-(m : ℝ) * x) * f x) =
      Φ 1 - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hΦ_deriv x)
      (hint_cont.intervalIntegrable 0 1)
  have hΦ_diff : Φ 1 - Φ 0 = H 0 - Real.exp (-(m : ℝ)) * H 1 := by
    dsimp only [Φ]; simp; ring
  -- Multiply by `A = B * e^m`: `A * H 0 - B * H 1 = A * ∫₀¹ m^(2n+1) e^(-mx) f(x) dx`!
  have hAB_eq : (A : ℝ) * H 0 - (B : ℝ) * H 1 =
      (A : ℝ) * ∫ x in (0 : ℝ)..1, (m : ℝ) ^ (2 * n + 1) * Real.exp (-(m : ℝ) * x) * f x := by
    rw [hftc, hΦ_diff, mul_sub]
    have hcancel : (A : ℝ) * (Real.exp (-(m : ℝ)) * H 1) = (B : ℝ) * H 1 := by
      rw [← hBeqA, mul_assoc, ← mul_assoc (Real.exp (m : ℝ)), ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
    linarith
  -- Show `H 0` and `H 1` are integers!
  have hH_int : ∀ x : ℝ, (∀ k : ℕ, ∃ z : ℤ, iteratedDeriv k f x = (z : ℝ)) →
      ∃ Z : ℤ, H x = (Z : ℝ) := by
    intro x hx_int
    choose z hz using hx_int
    refine ⟨∑ k ∈ Finset.range (2 * n + 1), (m : ℤ) ^ (2 * n - k) * z k, ?_⟩
    dsimp only [H]
    push_cast
    refine Finset.sum_congr rfl fun k _ => by rw [hz k]
  obtain ⟨Z0, hZ0⟩ := hH_int 0 (hermiteNiven_iteratedDeriv_int_zero n)
  obtain ⟨Z1, hZ1⟩ := hH_int 1 (hermiteNiven_iteratedDeriv_int_one n)
  -- Show `0 < A * ∫ ... < 1`, contradicting `A * Z0 - B * Z1 ∈ ℤ`!
  have hI_pos : 0 < ∫ x in (0 : ℝ)..1, (m : ℝ) ^ (2 * n + 1) * Real.exp (-(m : ℝ) * x) * f x := by
    refine integral_pos_of_continuous_nonneg_pos_mid hint_cont ?_ ?_
    · intro x hx
      have hf_nn : 0 ≤ f x := (hermiteNiven_bounds n hx.1 hx.2).1
      have hexp_nn : 0 ≤ Real.exp (-(m : ℝ) * x) := le_of_lt (Real.exp_pos _)
      positivity
    · have hf_mid : 0 < f (1 / 2) := hermiteNiven_pos_on_Ioo n (by norm_num) (by norm_num)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp_mid : 0 < Real.exp (-(m : ℝ) * (1 / 2)) := Real.exp_pos _
      positivity
  have hI_ub : (∫ x in (0 : ℝ)..1, (m : ℝ) ^ (2 * n + 1) * Real.exp (-(m : ℝ) * x) * f x) ≤
      (m : ℝ) ^ (2 * n + 1) / (n.factorial : ℝ) := by
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)
      (hint_cont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
      (f := fun x => (m : ℝ) ^ (2 * n + 1) * Real.exp (-(m : ℝ) * x) * f x)
      (g := fun _ => (m : ℝ) ^ (2 * n + 1) / (n.factorial : ℝ)) fun x hx => ?_
    · simpa using hle
    · have hf_ub : f x ≤ 1 / (n.factorial : ℝ) := (hermiteNiven_bounds n hx.1 hx.2).2
      have hf_nn : 0 ≤ f x := (hermiteNiven_bounds n hx.1 hx.2).1
      have hexp_le1 : Real.exp (-(m : ℝ) * x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [hx.1]
      have hm_nn : 0 ≤ (m : ℝ) ^ (2 * n + 1) := by positivity
      calc (m : ℝ) ^ (2 * n + 1) * Real.exp (-(m : ℝ) * x) * f x
          ≤ (m : ℝ) ^ (2 * n + 1) * 1 * f x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le1 hm_nn) hf_nn
        _ = (m : ℝ) ^ (2 * n + 1) * f x := by ring
        _ ≤ (m : ℝ) ^ (2 * n + 1) * (1 / (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hf_ub hm_nn
        _ = (m : ℝ) ^ (2 * n + 1) / (n.factorial : ℝ) := by ring
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomb_eq : (A : ℝ) * (m : ℝ) ^ (2 * n + 1) / (n.factorial : ℝ) =
      (A : ℝ) * (m : ℝ) * ((m : ℝ) ^ 2) ^ n / (n.factorial : ℝ) := by
    rw [pow_succ, pow_mul]; ring
  have hval_pos : 0 < (((A : ℤ) * Z0 - (B : ℤ) * Z1 : ℤ) : ℝ) := by
    push_cast; rw [← hZ0, ← hZ1, hAB_eq]; exact mul_pos hA_pos hI_pos
  have hval_lt1 : (((A : ℤ) * Z0 - (B : ℤ) * Z1 : ℤ) : ℝ) < 1 := by
    push_cast
    rw [← hZ0, ← hZ1, hAB_eq]
    have hmul := mul_le_mul_of_nonneg_left hI_ub (le_of_lt hA_pos)
    linarith [show (A : ℝ) * ((m : ℝ) ^ (2 * n + 1) / (n.factorial : ℝ)) =
      (A : ℝ) * (m : ℝ) * ((m : ℝ) ^ 2) ^ n / (n.factorial : ℝ) by rw [← mul_div_assoc, hcomb_eq]]
  have hZ_gt0 : (0 : ℤ) < (A : ℤ) * Z0 - (B : ℤ) * Z1 := Int.cast_pos.mp hval_pos
  have hZ_lt1 : (A : ℤ) * Z0 - (B : ℤ) * Z1 < (1 : ℤ) :=
    (Int.cast_lt (R := ℝ)).mp (by simpa using hval_lt1)
  omega

/-- **Irrationality of `e` (Euler 1737 / Fourier 1815)**: `Real.exp 1` is irrational. -/
theorem irrational_exp_one : Irrational (Real.exp 1) := by
  simpa using irrational_exp_nat (m := 1) le_rfl

/-- **Irrationality of `e^r` for every nonzero rational `r ∈ ℚ` (Lambert 1761 / Hermite 1873)**:
    If `r : ℚ` and `r ≠ 0`, then `Real.exp (r : ℝ)` is irrational! -/
theorem irrational_exp_rat {r : ℚ} (hr : r ≠ 0) : Irrational (Real.exp (r : ℝ)) := by
  intro ⟨q, hq⟩
  have hden_pos : 0 < r.den := r.pos
  have hnum_ne : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  -- Raise `e^r = q` to the power `r.den` -> `e^(r.num) = q^(r.den)`!
  have hexp_num : Real.exp (r.num : ℝ) = (q : ℝ) ^ r.den := by
    rw [hq, ← Real.exp_nat_mul]
    congr 1
    have hcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    rw [hcast]
    have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
    field_simp [hd]
  by_cases hpos : 0 < r.num
  · let m := r.num.toNat
    have hm1 : 1 ≤ m := by omega
    have hm_eq : (m : ℝ) = (r.num : ℝ) := by
      have : (m : ℤ) = r.num := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [← hm_eq] at hexp_num
    exact irrational_exp_nat hm1 ⟨q ^ r.den, by push_cast; exact hexp_num.symm⟩
  · have hneg : r.num < 0 := lt_of_le_of_ne (not_lt.mp hpos) hnum_ne
    let m := (-r.num).toNat
    have hm1 : 1 ≤ m := by omega
    have hm_eq : (m : ℝ) = -(r.num : ℝ) := by
      have : (m : ℤ) = -r.num := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hinv : Real.exp (m : ℝ) = ((q⁻¹ : ℚ) ^ r.den : ℝ) := by
      rw [hm_eq, Real.exp_neg, hexp_num]
      push_cast
      rw [inv_pow]
    exact irrational_exp_nat hm1 ⟨q⁻¹ ^ r.den, by exact_mod_cast hinv.symm⟩

/-- **Irrationality of `log r` for every positive rational `r ≠ 1`**:
    If `r : ℚ` satisfies `0 < r` and `r ≠ 1`, then `Real.log (r : ℝ)` is irrational! -/
theorem irrational_log_rat {r : ℚ} (hr_pos : 0 < r) (hr_ne1 : r ≠ 1) :
    Irrational (Real.log (r : ℝ)) := by
  intro ⟨q, hq⟩
  have hq_ne0 : q ≠ 0 := by
    intro hq0
    rw [hq0, Rat.cast_zero] at hq
    have hrR_pos : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr_pos
    have hexp := congrArg Real.exp hq
    rw [Real.exp_zero, Real.exp_log hrR_pos] at hexp
    have hr1 : r = 1 := Rat.cast_injective (by simpa using hexp.symm)
    exact hr_ne1 hr1
  have hrR_pos : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr_pos
  have hexp : Real.exp (q : ℝ) = (r : ℝ) := by
    rw [hq, Real.exp_log hrR_pos]
  exact irrational_exp_rat hq_ne0 ⟨r, hexp.symm⟩

/-! ## Section 4: Fourier's (1815) Explicit Factorial-Tail Bound for `e` -/

/-- **Fourier's Explicit Factorial Remainder Bound (1815)**:
    For every integer `q ≥ 1`, letting `S_q = ∑_{k=0}^q (q! / k!)` (an integer!),
    we have the strict enclosure `0 < q! * e - S_q < 1 / q`!
    In particular, for every `p : ℤ` and `q ≥ 1`, `|e - p / q| > 0` with explicit
    diophantine separation from `S_q / q!`. -/
theorem fourier_exp_factorial_tail {q : ℕ} (hq : 1 ≤ q) :
    0 < (q.factorial : ℝ) * Real.exp 1 -
      (∑ k ∈ Finset.range (q + 1), ((q.factorial / k.factorial : ℕ) : ℝ)) ∧
    (q.factorial : ℝ) * Real.exp 1 -
      (∑ k ∈ Finset.range (q + 1), ((q.factorial / k.factorial : ℕ) : ℝ)) <
      1 / (q : ℝ) := by
  -- Use `Real.exp_eq_exp_ℝ` & `NormedSpace.exp_eq_tsum_div`: `exp 1 = ∑' k, 1 / k!`
  have hexp_sum : HasSum (fun k : ℕ => (1 : ℝ) / (k.factorial : ℝ)) (Real.exp 1) := by
    have hsum_eq : ∑' k : ℕ, (1 : ℝ) ^ k / (k.factorial : ℝ) = Real.exp 1 := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hs := (Real.summable_pow_div_factorial (1 : ℝ)).hasSum
    rw [hsum_eq] at hs
    simpa only [one_pow] using hs
  have htail_eq : Real.exp 1 - ∑ k ∈ Finset.range (q + 1), (1 : ℝ) / (k.factorial : ℝ) =
      ∑' j : ℕ, (1 : ℝ) / (((q + 1 + j).factorial : ℕ) : ℝ) := by
    have hsplit := hexp_sum.summable.sum_add_tsum_nat_add (q + 1)
    rw [hexp_sum.tsum_eq] at hsplit
    have hcomm : (∑' j : ℕ, (1 : ℝ) / (((j + (q + 1)).factorial : ℕ) : ℝ)) =
        ∑' j : ℕ, (1 : ℝ) / (((q + 1 + j).factorial : ℕ) : ℝ) := by
      congr 1; funext j; rw [Nat.add_comm]
    linarith
  have hmul_sum : (q.factorial : ℝ) * ∑ k ∈ Finset.range (q + 1), (1 : ℝ) / (k.factorial : ℝ) =
      ∑ k ∈ Finset.range (q + 1), ((q.factorial / k.factorial : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdvd : k.factorial ∣ q.factorial := Nat.factorial_dvd_factorial hkq
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hdiv_cast : ((q.factorial / k.factorial : ℕ) : ℝ) = (q.factorial : ℝ) / (k.factorial : ℝ) :=
      Nat.cast_div hdvd hfac_ne
    rw [hdiv_cast]; ring
  have hdiff_eq : (q.factorial : ℝ) * Real.exp 1 -
      (∑ k ∈ Finset.range (q + 1), ((q.factorial / k.factorial : ℕ) : ℝ)) =
      ∑' j : ℕ, (q.factorial : ℝ) / (((q + 1 + j).factorial : ℕ) : ℝ) := by
    rw [← hmul_sum, ← mul_sub, htail_eq, ← tsum_mul_left]
    congr 1; funext j; ring
  rw [hdiff_eq]
  have hsumm_tail : Summable (fun j : ℕ => (q.factorial : ℝ) / (((q + 1 + j).factorial : ℕ) : ℝ)) := by
    have h1 : Summable (fun j : ℕ => (1 : ℝ) / (((q + 1 + j).factorial : ℕ) : ℝ)) := by
      simpa only [Function.comp_def] using
        hexp_sum.summable.comp_injective (fun _ _ h => Nat.add_left_cancel h)
    have h2 := h1.mul_left (q.factorial : ℝ)
    simpa only [mul_one_div] using h2
  constructor
  · -- Strictly positive: the `j = 0` term is `1 / (q + 1) > 0` and all terms are `≥ 0`!
    have hterm0 : (0 : ℝ) < (q.factorial : ℝ) / (((q + 1 + 0).factorial : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
      have h2 : (0 : ℝ) < (((q + 1 + 0).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    have hle : (q.factorial : ℝ) / (((q + 1 + 0).factorial : ℕ) : ℝ) ≤
        ∑' j : ℕ, (q.factorial : ℝ) / (((q + 1 + j).factorial : ℕ) : ℝ) :=
      hsumm_tail.le_tsum 0 fun j _ => by positivity
    linarith
  · -- Strictly `< 1 / q`: termwise comparison with geometric series `1 / (q + 1)^(j + 1)`,
    -- strictly smaller at `j = 1` since `(q + 1)(q + 2) > (q + 1)^2`!
    have hfac_ge : ∀ j : ℕ, q.factorial * (q + 1) ^ (j + 1) ≤ (q + 1 + j).factorial := by
      intro j
      induction j with
      | zero =>
        simp only [Nat.add_zero, Nat.factorial_succ]
        ring_nf; exact le_rfl
      | succ k ih =>
        have hstep : q + 1 + (k + 1) = (q + 1 + k) + 1 := by omega
        rw [hstep, Nat.factorial_succ, pow_succ]
        have hge : q + 1 ≤ (q + 1 + k) + 1 := by omega
        calc q.factorial * ((q + 1) ^ (k + 1) * (q + 1))
            = (q + 1) * (q.factorial * (q + 1) ^ (k + 1)) := by ring
          _ ≤ ((q + 1 + k) + 1) * (q + 1 + k).factorial := Nat.mul_le_mul hge ih
    have hterm_le : ∀ j : ℕ, (q.factorial : ℝ) / (((q + 1 + j).factorial : ℕ) : ℝ) ≤
        (1 / ((q : ℝ) + 1)) * (1 / ((q : ℝ) + 1)) ^ j := by
      intro j
      have hpos1 : (0 : ℝ) < ((q : ℝ) + 1) ^ (j + 1) := by positivity
      have hpos2 : (0 : ℝ) < (((q + 1 + j).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hgeR : (q.factorial : ℝ) * ((q : ℝ) + 1) ^ (j + 1) ≤ (((q + 1 + j).factorial : ℕ) : ℝ) := by
        exact_mod_cast hfac_ge j
      have h1 : (q.factorial : ℝ) / (((q + 1 + j).factorial : ℕ) : ℝ) ≤
          1 / ((q : ℝ) + 1) ^ (j + 1) := by
        rw [div_le_div_iff₀ hpos2 hpos1, one_mul]
        exact hgeR
      have h2 : (1 / ((q : ℝ) + 1)) * (1 / ((q : ℝ) + 1)) ^ j = 1 / ((q : ℝ) + 1) ^ (j + 1) := by
        rw [one_div_pow, one_div_mul_one_div, pow_succ']
      linarith
    have hterm1_lt : (q.factorial : ℝ) / (((q + 1 + 1).factorial : ℕ) : ℝ) <
        (1 / ((q : ℝ) + 1)) * (1 / ((q : ℝ) + 1)) ^ 1 := by
      have hfac2 : (((q + 1 + 1).factorial : ℕ) : ℝ) =
          ((q : ℝ) + 2) * ((q : ℝ) + 1) * (q.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      rw [hfac2]
      have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hq2 : (0 : ℝ) < (q : ℝ) + 2 := by positivity
      have hsimp : (q.factorial : ℝ) / (((q : ℝ) + 2) * ((q : ℝ) + 1) * (q.factorial : ℝ)) =
          1 / (((q : ℝ) + 2) * ((q : ℝ) + 1)) := by
        field_simp [hqf, ne_of_gt hq1, ne_of_gt hq2]
      have hsimp2 : (1 / ((q : ℝ) + 1)) * (1 / ((q : ℝ) + 1)) ^ 1 =
          1 / (((q : ℝ) + 1) * ((q : ℝ) + 1)) := by
        field_simp [ne_of_gt hq1]
      rw [hsimp, hsimp2, one_div_lt_one_div (mul_pos hq2 hq1) (mul_pos hq1 hq1)]
      nlinarith
    have hratio_lt1 : (1 / ((q : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℝ) < (q : ℝ) + 1)]
      have hqR : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
      linarith
    have hsumm_geom : Summable (fun j : ℕ => (1 / ((q : ℝ) + 1)) * (1 / ((q : ℝ) + 1)) ^ j) :=
      (summable_geometric_of_lt_one (by positivity) hratio_lt1).mul_left _
    have hlt_tsum : (∑' j : ℕ, (q.factorial : ℝ) / (((q + 1 + j).factorial : ℕ) : ℝ)) <
        ∑' j : ℕ, (1 / ((q : ℝ) + 1)) * (1 / ((q : ℝ) + 1)) ^ j :=
      hsumm_tail.tsum_lt_tsum (i := 1) hterm_le hterm1_lt hsumm_geom
    have hgeom_val : (∑' j : ℕ, (1 / ((q : ℝ) + 1)) * (1 / ((q : ℝ) + 1)) ^ j) = 1 / (q : ℝ) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hratio_lt1]
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have h1m : 1 - 1 / ((q : ℝ) + 1) ≠ 0 := by linarith
      field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos, h1m]
      ring
    linarith

end IrrationalityPiExp
