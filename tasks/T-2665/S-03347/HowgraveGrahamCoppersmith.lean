import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Howgrave-Graham (1997) Small-Root Lifting & Coppersmith (1996) `N^(1/d)` Barrier

Standalone Lean 4 + Mathlib formalization for `T-2665` (`D-06`):
1. Exact Cauchy-Schwarz `L_1`-to-`L_2` norm bridge over `ℤ`, `ℚ`, and `ℝ`:
   - `(∑ j : Fin w, |v j|)^2 ≤ w * ∑ j : Fin w, (v j)^2`,
   - `∑ j : Fin w, |v j| ≤ Real.sqrt w * Real.sqrt (∑ j : Fin w, (v j)^2)`.
2. Howgrave-Graham (1997) modular small-root lifting theorems:
   - Triangle-inequality bound `|polyEval h x₀| ≤ scaledL1 h X` whenever `|x₀| ≤ X`,
   - `howgrave_graham_l1`: `M ∣ polyEval h x₀` and `scaledL1 h X < M` imply `polyEval h x₀ = 0` in `ℤ`,
   - `howgrave_graham_l2_sq`: `M ∣ polyEval h x₀` and `w * scaledL2Sq h X < M^2` imply `polyEval h x₀ = 0` in `ℤ`,
   - `howgrave_graham_l2_real`: `Real.sqrt w * Real.sqrt (scaledL2Sq h X) < M` implies `polyEval h x₀ = 0` in `ℤ`,
   - Shift-polynomial modular root preservation: every Coppersmith shift polynomial
     `N^(m - i) * x^j * f(x)^i` (`0 ≤ i < m`), `x^j * f(x)^m`, and any integer linear
     combination thereof vanishes mod `N^m` at any root `x₀` of `f(x) ≡ 0 (mod N)`.
3. Exact Coppersmith triangular shift-lattice determinant identity & sharp `N^(1/d)` barrier:
   - Exact `N`-exponent sum `E_N = d * (m * (m + 1) / 2)` and `X`-exponent sum `E_X = w * (w - 1) / 2`,
   - Exact product identity for the lower-triangular shift matrix determinant via `Matrix.det_of_lowerTriangular`:
     `det(L) = N^(d * (m * (m + 1) / 2)) * X^(w * (w - 1) / 2)`,
   - Exact algebraic gap identity `2 * E_X - 2 * d * (m * w - E_N) = t * (t - 1) + d * (d - 1) * m`,
   - Unconditional `N^(1/d)` barrier: for every `d ≥ 2`, `m ≥ 1`, `t : ℕ`, and `N ≥ 2`,
     if `X ^ d ≥ N` then `N ^ E_N * X ^ E_X > N ^ (m * w)` (determinant feasibility `det(L) < N^(m*w)`
     is strictly impossible at or above `X = N^(1/d)`),
   - Asymptotic tightness at `t = 0`: `1 / d - (m - 1) / (d * m - 1) = (d - 1) / (d * (d * m - 1))` in `ℚ`.
-/

namespace HowgraveGrahamCoppersmith

open scoped BigOperators
open Polynomial

/-! ## Part 1: Exact Cauchy-Schwarz `L_1`-to-`L_2` Norm Bridge -/

section CauchySchwarz

/-- Exact algebraic sum-of-squares expansion for Cauchy-Schwarz over any commutative ring `R`:
`w * ∑ j, (a j)^2 - (∑ j, a j)^2 = (1/2) * ∑ i, ∑ j, (a i - a j)^2` (stated in `2 *` form). -/
theorem two_mul_card_mul_sum_sq_sub_sq_sum {R : Type*} [CommRing R] {w : ℕ} (a : Fin w → R) :
    2 * ((w : R) * (∑ j : Fin w, (a j) ^ 2) - (∑ j : Fin w, a j) ^ 2) =
      ∑ i : Fin w, ∑ j : Fin w, (a i - a j) ^ 2 := by
  have hexp :
      ∑ i : Fin w, ∑ j : Fin w, (a i - a j) ^ 2 =
        (∑ i : Fin w, ∑ _j : Fin w, (a i) ^ 2)
        - 2 * (∑ i : Fin w, ∑ j : Fin w, a i * a j)
        + (∑ _i : Fin w, ∑ j : Fin w, (a j) ^ 2) := by
    have hterm : ∀ i j : Fin w, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * (a i * a j) + (a j) ^ 2 := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp]
  have h1 : (∑ i : Fin w, ∑ _j : Fin w, (a i) ^ 2) = (w : R) * (∑ i : Fin w, (a i) ^ 2) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have h2 : (∑ _i : Fin w, ∑ j : Fin w, (a j) ^ 2) = (w : R) * (∑ j : Fin w, (a j) ^ 2) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : (∑ i : Fin w, ∑ j : Fin w, a i * a j) = (∑ i : Fin w, a i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  rw [h1, h2, h3]
  ring

/-- Cauchy-Schwarz `L_1`-to-`L_2` inequality over `ℤ`: `(∑ |v j|)^2 ≤ w * ∑ (v j)^2`. -/
theorem sq_sum_abs_le_card_mul_sum_sq_int {w : ℕ} (v : Fin w → ℤ) :
    (∑ j : Fin w, |v j|) ^ 2 ≤ (w : ℤ) * (∑ j : Fin w, (v j) ^ 2) := by
  have hsq : ∀ j : Fin w, |v j| ^ 2 = (v j) ^ 2 := fun j => sq_abs (v j)
  have hdiff :
      2 * ((w : ℤ) * (∑ j : Fin w, |v j| ^ 2) - (∑ j : Fin w, |v j|) ^ 2) =
        ∑ i : Fin w, ∑ j : Fin w, (|v i| - |v j|) ^ 2 :=
    two_mul_card_mul_sum_sq_sub_sq_sum (fun j => |v j|)
  have hnn : 0 ≤ ∑ i : Fin w, ∑ j : Fin w, (|v i| - |v j|) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  simp_rw [hsq] at hdiff
  linarith

/-- Cauchy-Schwarz `L_1`-to-`L_2` inequality over `ℚ`: `(∑ |v j|)^2 ≤ w * ∑ (v j)^2`. -/
theorem sq_sum_abs_le_card_mul_sum_sq_rat {w : ℕ} (v : Fin w → ℚ) :
    (∑ j : Fin w, |v j|) ^ 2 ≤ (w : ℚ) * (∑ j : Fin w, (v j) ^ 2) := by
  have hsq : ∀ j : Fin w, |v j| ^ 2 = (v j) ^ 2 := fun j => sq_abs (v j)
  have hdiff :
      2 * ((w : ℚ) * (∑ j : Fin w, |v j| ^ 2) - (∑ j : Fin w, |v j|) ^ 2) =
        ∑ i : Fin w, ∑ j : Fin w, (|v i| - |v j|) ^ 2 :=
    two_mul_card_mul_sum_sq_sub_sq_sum (fun j => |v j|)
  have hnn : 0 ≤ ∑ i : Fin w, ∑ j : Fin w, (|v i| - |v j|) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  simp_rw [hsq] at hdiff
  linarith

/-- Cauchy-Schwarz `L_1`-to-`L_2` inequality over `ℝ`: `(∑ |v j|)^2 ≤ w * ∑ (v j)^2`. -/
theorem sq_sum_abs_le_card_mul_sum_sq_real {w : ℕ} (v : Fin w → ℝ) :
    (∑ j : Fin w, |v j|) ^ 2 ≤ (w : ℝ) * (∑ j : Fin w, (v j) ^ 2) := by
  have hsq : ∀ j : Fin w, |v j| ^ 2 = (v j) ^ 2 := fun j => sq_abs (v j)
  have hdiff :
      2 * ((w : ℝ) * (∑ j : Fin w, |v j| ^ 2) - (∑ j : Fin w, |v j|) ^ 2) =
        ∑ i : Fin w, ∑ j : Fin w, (|v i| - |v j|) ^ 2 :=
    two_mul_card_mul_sum_sq_sub_sq_sum (fun j => |v j|)
  have hnn : 0 ≤ ∑ i : Fin w, ∑ j : Fin w, (|v i| - |v j|) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  simp_rw [hsq] at hdiff
  linarith

/-- Square-root form of the `L_1`-to-`L_2` bridge over `ℝ`:
`∑ |v j| ≤ Real.sqrt w * Real.sqrt (∑ (v j)^2)`. -/
theorem l1_le_sqrt_mul_l2_real {w : ℕ} (v : Fin w → ℝ) :
    (∑ j : Fin w, |v j|) ≤ Real.sqrt (w : ℝ) * Real.sqrt (∑ j : Fin w, (v j) ^ 2) := by
  have h1 : 0 ≤ ∑ j : Fin w, |v j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h2 : 0 ≤ (w : ℝ) := Nat.cast_nonneg w
  have h3 : 0 ≤ ∑ j : Fin w, (v j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [← Real.sqrt_mul h2, ← Real.sqrt_sq h1]
  exact Real.sqrt_le_sqrt (sq_sum_abs_le_card_mul_sum_sq_real v)

end CauchySchwarz

/-! ## Part 2: Howgrave-Graham (1997) Modular Small-Root Lifting Theorems -/

section HowgraveGraham

/-- Integer polynomial evaluation `h(x) = ∑_{j < w} h_j * x^j`. -/
def polyEval {w : ℕ} (h : Fin w → ℤ) (x : ℤ) : ℤ :=
  ∑ j : Fin w, h j * x ^ j.val

/-- Scaled `L_1` norm `‖h(X)‖₁ = ∑_{j < w} |h_j * X^j|`. -/
def scaledL1 {w : ℕ} (h : Fin w → ℤ) (X : ℤ) : ℤ :=
  ∑ j : Fin w, |h j * X ^ j.val|

/-- Scaled squared `L_2` norm `‖h(X)‖₂² = ∑_{j < w} (h_j * X^j)^2`. -/
def scaledL2Sq {w : ℕ} (h : Fin w → ℤ) (X : ℤ) : ℤ :=
  ∑ j : Fin w, (h j * X ^ j.val) ^ 2

/-- For `|x₀| ≤ X`, `|h(x₀)| ≤ ‖h(X)‖₁`. -/
theorem abs_polyEval_le_scaledL1 {w : ℕ} (h : Fin w → ℤ) {x₀ X : ℤ}
    (hx : |x₀| ≤ X) :
    |polyEval h x₀| ≤ scaledL1 h X := by
  have hX : 0 ≤ X := le_trans (abs_nonneg x₀) hx
  unfold polyEval scaledL1
  calc
    |∑ j : Fin w, h j * x₀ ^ j.val|
        ≤ ∑ j : Fin w, |h j * x₀ ^ j.val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin w, |h j * X ^ j.val| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hX]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x₀) hx j.val) (abs_nonneg _)

/-- Any integer multiple `a` of `M` satisfying `|a| < M` must be `0`. -/
theorem int_eq_zero_of_dvd_and_abs_lt {M a : ℤ} (hdvd : M ∣ a) (hlt : |a| < M) :
    a = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  by_contra hne
  have hk_ne : k ≠ 0 := fun hk => hne (by simp [hk])
  have hM_pos : 0 < M := lt_of_le_of_lt (abs_nonneg _) hlt
  have hk_ge : 1 ≤ |k| := Int.one_le_abs hk_ne
  have hmul : M ≤ |M * k| := by
    rw [abs_mul, abs_of_pos hM_pos]
    nlinarith
  linarith

/-- **Howgrave-Graham (1997) `L_1` Small-Root Lifting Theorem**:
if `M ∣ h(x₀)`, `|x₀| ≤ X`, and `‖h(X)‖₁ < M`, then `h(x₀) = 0` identically over `ℤ`. -/
theorem howgrave_graham_l1 {w : ℕ} (h : Fin w → ℤ) {x₀ X M : ℤ}
    (hdvd : M ∣ polyEval h x₀) (hx : |x₀| ≤ X) (hnorm : scaledL1 h X < M) :
    polyEval h x₀ = 0 :=
  int_eq_zero_of_dvd_and_abs_lt hdvd (lt_of_le_of_lt (abs_polyEval_le_scaledL1 h hx) hnorm)

/-- **Howgrave-Graham (1997) Exact Integer `L_2` Lifting Theorem**:
if `M ∣ h(x₀)`, `|x₀| ≤ X`, `0 ≤ M`, and `w * ‖h(X)‖₂² < M^2`, then `h(x₀) = 0` over `ℤ`. -/
theorem howgrave_graham_l2_sq {w : ℕ} (h : Fin w → ℤ) {x₀ X M : ℤ}
    (hdvd : M ∣ polyEval h x₀) (hx : |x₀| ≤ X) (hM : 0 ≤ M)
    (hnorm : (w : ℤ) * scaledL2Sq h X < M ^ 2) :
    polyEval h x₀ = 0 := by
  have hcs : (scaledL1 h X) ^ 2 ≤ (w : ℤ) * scaledL2Sq h X :=
    sq_sum_abs_le_card_mul_sum_sq_int (fun j => h j * X ^ j.val)
  have hsq_lt : (scaledL1 h X) ^ 2 < M ^ 2 := lt_of_le_of_lt hcs hnorm
  have hl1_nn : 0 ≤ scaledL1 h X := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hl1_lt : scaledL1 h X < M := by nlinarith
  exact howgrave_graham_l1 h hdvd hx hl1_lt

/-- **Howgrave-Graham (1997) Real `L_2` Lifting Theorem**:
if `M ∣ h(x₀)`, `|x₀| ≤ X`, `0 ≤ M`, and `√w * ‖h(X)‖₂ < M` in `ℝ`,
then `h(x₀) = 0` identically over `ℤ`. -/
theorem howgrave_graham_l2_real {w : ℕ} (h : Fin w → ℤ) {x₀ X M : ℤ}
    (hdvd : M ∣ polyEval h x₀) (hx : |x₀| ≤ X) (hM : 0 ≤ M)
    (hnorm : Real.sqrt (w : ℝ) * Real.sqrt (scaledL2Sq h X : ℝ) < (M : ℝ)) :
    polyEval h x₀ = 0 := by
  have hsq_nn : 0 ≤ (scaledL2Sq h X : ℝ) := by
    unfold scaledL2Sq
    push_cast
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hw_nn : 0 ≤ (w : ℝ) := Nat.cast_nonneg w
  have hlhs_nn : 0 ≤ Real.sqrt (w : ℝ) * Real.sqrt (scaledL2Sq h X : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq_real : (w : ℝ) * (scaledL2Sq h X : ℝ) < (M : ℝ) ^ 2 := by
    have hlt2 := sq_lt_sq' (by linarith) hnorm
    rwa [mul_pow, Real.sq_sqrt hw_nn, Real.sq_sqrt hsq_nn] at hlt2
  have hsq_int : (w : ℤ) * scaledL2Sq h X < M ^ 2 := by
    exact_mod_cast hsq_real
  exact howgrave_graham_l2_sq h hdvd hx hM hsq_int

/-- Every Coppersmith `N`-shift polynomial `g_{i,j}(x) = N^(m - i) * x^j * f(x)^i` (`i ≤ m`)
vanishes modulo `N^m` at every root `x₀` of `f(x) ≡ 0 (mod N)`. -/
theorem coppersmith_nshift_dvd {N : ℤ} {m i j : ℕ} (hi : i ≤ m)
    (f : Polynomial ℤ) {x₀ : ℤ} (hroot : N ∣ f.eval x₀) :
    N ^ m ∣ (C (N ^ (m - i)) * X ^ j * f ^ i).eval x₀ := by
  simp only [eval_mul, eval_pow, eval_C, eval_X]
  rcases hroot with ⟨q, hq⟩
  rw [hq]
  refine ⟨x₀ ^ j * q ^ i, ?_⟩
  rw [mul_pow]
  have hpow : N ^ (m - i) * N ^ i = N ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  calc
    N ^ (m - i) * x₀ ^ j * (N ^ i * q ^ i)
        = (N ^ (m - i) * N ^ i) * (x₀ ^ j * q ^ i) := by ring
    _ = N ^ m * (x₀ ^ j * q ^ i) := by rw [hpow]

/-- Every Coppersmith `x`-shift polynomial `x^j * f(x)^m` vanishes modulo `N^m` at `x₀`. -/
theorem coppersmith_xshift_dvd {N : ℤ} {m j : ℕ}
    (f : Polynomial ℤ) {x₀ : ℤ} (hroot : N ∣ f.eval x₀) :
    N ^ m ∣ (X ^ j * f ^ m).eval x₀ := by
  have h := coppersmith_nshift_dvd (N := N) (m := m) (i := m) (j := j) (le_refl m) f hroot
  simpa using h

/-- Any integer linear combination of polynomials vanishing mod `M` at `x₀` vanishes mod `M` at `x₀`. -/
theorem linear_comb_dvd_eval {w : ℕ} {M x₀ : ℤ} (g : Fin w → Polynomial ℤ) (c : Fin w → ℤ)
    (hg : ∀ k : Fin w, M ∣ (g k).eval x₀) :
    M ∣ (∑ k : Fin w, C (c k) * g k).eval x₀ := by
  have hgen : ∀ s : Finset (Fin w), M ∣ (∑ k ∈ s, C (c k) * g k).eval x₀ := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
        simp
    | cons a s ha ih =>
        rw [Finset.sum_cons, eval_add, eval_mul, eval_C]
        exact dvd_add (dvd_mul_of_dvd_right (hg a) (c a)) ih
  exact hgen Finset.univ

end HowgraveGraham

/-! ## Part 3: Exact Coppersmith Triangular Determinant Identity & Sharp `N^(1/d)` Barrier -/

section CoppersmithBarrier

/-- Sum of `N`-exponents across the `d * m` rows of the Coppersmith shift basis:
`E_N(d, m) = d * ∑_{i=0}^{m-1} (m - i) = d * m * (m + 1) / 2`. -/
def coppersmithNExp (d m : ℕ) : ℕ :=
  d * (m * (m + 1) / 2)

/-- Sum of `X`-exponents across all `w = d * m + t` rows:
`E_X(w) = ∑_{k=0}^{w-1} k = w * (w - 1) / 2`. -/
def coppersmithXExp (w : ℕ) : ℕ :=
  w * (w - 1) / 2

/-- Evenness helper: `2 ∣ n * (n + 1)` for every natural number `n`. -/
theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k * (n + 1), ?_⟩
    rw [hk]
    ring
  · refine ⟨n * (k + 1), ?_⟩
    rw [hk]
    ring

/-- Evenness helper: `2 ∣ w * (w - 1)` for every natural number `w`. -/
theorem two_dvd_mul_pred (w : ℕ) : 2 ∣ w * (w - 1) := by
  cases w with
  | zero => simp
  | succ n =>
      simpa [Nat.mul_comm] using two_dvd_mul_succ n

/-- Exact double-exponent identity for `E_N`: `2 * coppersmithNExp d m = d * m * (m + 1)`. -/
theorem two_mul_coppersmithNExp (d m : ℕ) :
    2 * coppersmithNExp d m = d * m * (m + 1) := by
  unfold coppersmithNExp
  have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Nat.mul_div_cancel' (two_dvd_mul_succ m)
  calc
    2 * (d * (m * (m + 1) / 2)) = d * (2 * (m * (m + 1) / 2)) := by ring
    _ = d * (m * (m + 1)) := by rw [h2]
    _ = d * m * (m + 1) := by ring

/-- Exact double-exponent identity for `E_X`: `2 * coppersmithXExp w = w * (w - 1)`. -/
theorem two_mul_coppersmithXExp (w : ℕ) :
    2 * coppersmithXExp w = w * (w - 1) := by
  unfold coppersmithXExp
  exact Nat.mul_div_cancel' (two_dvd_mul_pred w)

/-- Exact `Finset.range` sum of `N`-exponents: `∑_{i < m} d * (m - i) = coppersmithNExp d m`. -/
theorem sum_nshift_exponents (d m : ℕ) :
    (∑ i ∈ Finset.range m, d * (m - i)) = coppersmithNExp d m := by
  have h2 : 2 * (∑ i ∈ Finset.range m, d * (m - i)) = 2 * coppersmithNExp d m := by
    rw [two_mul_coppersmithNExp]
    induction m with
    | zero => simp
    | succ k ih =>
        have hstep :
            ∑ i ∈ Finset.range (k + 1), d * (k + 1 - i) =
              d * (k + 1) + ∑ i ∈ Finset.range k, d * (k - i) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
        rw [hstep, mul_add, ih]
        ring
  omega

/-- Exact `Finset.range` sum of `X`-exponents: `∑_{k < w} k = coppersmithXExp w`. -/
theorem sum_xshift_exponents (w : ℕ) :
    (∑ k ∈ Finset.range w, k) = coppersmithXExp w := by
  have h2 : 2 * (∑ k ∈ Finset.range w, k) = 2 * coppersmithXExp w := by
    rw [two_mul_coppersmithXExp]
    induction w with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        cases k with
        | zero => simp
        | succ j =>
            simp only [Nat.add_sub_cancel]
            ring
  omega

/-- Diagonal entry of row `k` in the `w = d * m + t` Coppersmith shift lattice:
`N^(m - k / d) * X^k` for `k < d * m`, and `X^k` for `k ≥ d * m`. -/
def coppersmithDiag (N X : ℤ) (d m : ℕ) (k : ℕ) : ℤ :=
  (if k < d * m then N ^ (m - k / d) else 1) * X ^ k

/-- Sum of `N`-shift exponents across all `w = d * m + t` rows equals `coppersmithNExp d m`. -/
theorem sum_coppersmithDiag_N_exp (d m t : ℕ) (hd : 0 < d) :
    (∑ k ∈ Finset.range (d * m + t), if k < d * m then m - k / d else 0) =
      coppersmithNExp d m := by
  rw [Finset.sum_range_add]
  have htail :
      (∑ x ∈ Finset.range t, if d * m + x < d * m then m - (d * m + x) / d else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hnot : ¬ (d * m + x < d * m) := by omega
    simp [hnot]
  rw [htail, add_zero]
  have hhead :
      (∑ k ∈ Finset.range (d * m), if k < d * m then m - k / d else 0) =
        ∑ k ∈ Finset.range (d * m), (m - k / d) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    simp [hk]
  rw [hhead, ← sum_nshift_exponents d m]
  clear htail hhead t
  induction m with
  | zero => simp
  | succ k ih =>
      have hmul : d * (k + 1) = d * k + d := by ring
      rw [hmul, Finset.sum_range_add]
      have hblock :
          (∑ x ∈ Finset.range d, (k + 1 - (d * k + x) / d)) = d := by
        have hterm : ∀ x ∈ Finset.range d, k + 1 - (d * k + x) / d = 1 := by
          intro x hx
          rw [Finset.mem_range] at hx
          have hdiv : (d * k + x) / d = k := by
            rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hx, add_zero]
          rw [hdiv]
          omega
        rw [Finset.sum_congr rfl hterm]
        simp
      have hshift :
          (∑ x ∈ Finset.range (d * k), (k + 1 - x / d)) =
            d * k + ∑ x ∈ Finset.range (d * k), (k - x / d) := by
        have hterm : ∀ x ∈ Finset.range (d * k), k + 1 - x / d = 1 + (k - x / d) := by
          intro x hx
          rw [Finset.mem_range] at hx
          have hlt : x / d < k := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using hx)
          omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        simp
      rw [hblock, hshift, ih]
      have hrhs :
          (∑ i ∈ Finset.range (k + 1), d * (k + 1 - i)) =
            d * (k + 1) + ∑ i ∈ Finset.range k, d * (k - i) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
      rw [hrhs]
      ring

/-- Exact determinant formula for any lower-triangular Coppersmith shift-lattice matrix
`L : Matrix (Fin (d * m + t)) (Fin (d * m + t)) ℤ` whose diagonal is `coppersmithDiag N X d m`:
`det L = N^(d * m * (m + 1) / 2) * X^(w * (w - 1) / 2)`. -/
theorem coppersmith_triangular_det {d m t : ℕ} (hd : 0 < d) (N X : ℤ)
    (L : Matrix (Fin (d * m + t)) (Fin (d * m + t)) ℤ)
    (hlow : L.BlockTriangular OrderDual.toDual)
    (hdiag : ∀ k : Fin (d * m + t), L k k = coppersmithDiag N X d m k.val) :
    L.det = N ^ coppersmithNExp d m * X ^ coppersmithXExp (d * m + t) := by
  rw [Matrix.det_of_isLowerTriangular L hlow]
  simp_rw [hdiag, coppersmithDiag, Finset.prod_mul_distrib]
  have hX : (∏ k : Fin (d * m + t), X ^ k.val) = X ^ coppersmithXExp (d * m + t) := by
    rw [Fin.prod_univ_eq_prod_range (fun k => X ^ k), Finset.prod_pow_eq_pow_sum,
      sum_xshift_exponents]
  have hN :
      (∏ k : Fin (d * m + t), if k.val < d * m then N ^ (m - k.val / d) else (1 : ℤ)) =
        N ^ coppersmithNExp d m := by
    have hpow : ∀ k : Fin (d * m + t),
        (if k.val < d * m then N ^ (m - k.val / d) else (1 : ℤ)) =
          N ^ (if k.val < d * m then m - k.val / d else 0) := by
      intro k
      split_ifs <;> simp
    simp_rw [hpow]
    rw [Fin.prod_univ_eq_prod_range (fun k => N ^ (if k < d * m then m - k / d else 0)),
      Finset.prod_pow_eq_pow_sum, sum_coppersmithDiag_N_exp d m t hd]
  rw [hN, hX]

/-- Exact Coppersmith gap identity (`w = d * m + t`):
`2 * E_X(w) + 2 * d * E_N(d, m) = 2 * d * m * w + t * (t - 1) + d * (d - 1) * m`. -/
theorem coppersmith_exponent_gap_identity (d m t : ℕ) :
    2 * coppersmithXExp (d * m + t) + 2 * d * coppersmithNExp d m =
      2 * d * m * (d * m + t) + t * (t - 1) + d * (d - 1) * m := by
  have hN := two_mul_coppersmithNExp d m
  have hX := two_mul_coppersmithXExp (d * m + t)
  have hN_mul : 2 * d * coppersmithNExp d m = d * (d * m * (m + 1)) := by
    calc
      2 * d * coppersmithNExp d m = d * (2 * coppersmithNExp d m) := by ring
      _ = d * (d * m * (m + 1)) := by rw [hN]
  rw [hX, hN_mul]
  cases d with
  | zero => simp
  | succ d' =>
      cases t with
      | zero =>
          cases m with
          | zero => simp
          | succ m' =>
              simp only [add_zero, Nat.add_sub_cancel]
              have hpos : 1 ≤ (d' + 1) * (m' + 1) := Nat.mul_pos (by omega) (by omega)
              zify [hpos]
              ring
      | succ t' =>
          simp only [Nat.add_sub_cancel]
          have hpos : 1 ≤ (d' + 1) * m + (t' + 1) := by omega
          zify [hpos]
          ring

/-- Helper: `coppersmithNExp d m ≤ m * (d * m + t)` for all `d, m, t`. -/
theorem coppersmithNExp_le_mul (d m t : ℕ) :
    coppersmithNExp d m ≤ m * (d * m + t) := by
  have hN := two_mul_coppersmithNExp d m
  cases m with
  | zero => simp [coppersmithNExp]
  | succ m' =>
      have h1 : d * (m' + 1) ≤ d * (m' + 1) * (m' + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos m')
      have hsq : d * (m' + 1) * (m' + 1 + 1) ≤ 2 * ((m' + 1) * (d * (m' + 1) + t)) := by
        calc
          d * (m' + 1) * (m' + 1 + 1)
              = d * (m' + 1) * (m' + 1) + d * (m' + 1) := by ring
          _ ≤ d * (m' + 1) * (m' + 1) + d * (m' + 1) * (m' + 1) := Nat.add_le_add_left h1 _
          _ ≤ 2 * ((m' + 1) * (d * (m' + 1) + t)) := by
              have : 0 ≤ 2 * ((m' + 1) * t) := Nat.zero_le _
              linarith
      omega

/-- For every `d, m, t : ℕ`, `d * (m * w - E_N) ≤ E_X`. -/
theorem coppersmith_exponent_le (d m t : ℕ) :
    d * (m * (d * m + t) - coppersmithNExp d m) ≤ coppersmithXExp (d * m + t) := by
  have hgap := coppersmith_exponent_gap_identity d m t
  have hEN : coppersmithNExp d m ≤ m * (d * m + t) := coppersmithNExp_le_mul d m t
  have h2 :
      2 * (d * (m * (d * m + t) - coppersmithNExp d m)) ≤ 2 * coppersmithXExp (d * m + t) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have hassoc1 : 2 * (d * (m * (d * m + t))) = 2 * d * m * (d * m + t) := by ring
    have hassoc2 : 2 * (d * coppersmithNExp d m) = 2 * d * coppersmithNExp d m := by ring
    rw [hassoc1, hassoc2]
    omega
  omega

/-- For every `d ≥ 2`, `m ≥ 1`, and `t : ℕ`, the strict barrier `d * (m * w - E_N) < E_X` holds! -/
theorem coppersmith_strict_exponent_barrier {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (t : ℕ) :
    d * (m * (d * m + t) - coppersmithNExp d m) < coppersmithXExp (d * m + t) := by
  have hgap := coppersmith_exponent_gap_identity d m t
  have hpos : 2 ≤ d * (d - 1) * m := by
    have h1 : 1 ≤ d - 1 := by omega
    have h2 : 2 ≤ d * (d - 1) := by nlinarith
    nlinarith
  have h2 :
      2 * (d * (m * (d * m + t) - coppersmithNExp d m)) < 2 * coppersmithXExp (d * m + t) := by
    have hEN : d * coppersmithNExp d m ≤ d * (m * (d * m + t)) :=
      Nat.mul_le_mul_left d (coppersmithNExp_le_mul d m t)
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have hassoc1 : 2 * (d * (m * (d * m + t))) = 2 * d * m * (d * m + t) := by ring
    have hassoc2 : 2 * (d * coppersmithNExp d m) = 2 * d * coppersmithNExp d m := by ring
    rw [hassoc1, hassoc2]
    omega
  omega

/-- **Unconditional Coppersmith `N^(1/d)` Determinant Barrier**:
for any degree `d ≥ 2`, modulus `N ≥ 2`, and ANY Coppersmith shift parameters `m ≥ 1, t : ℕ`
(`w = d * m + t`), if `X ^ d ≥ N` (i.e. `X ≥ N^(1/d)`), then the Coppersmith determinant
strictly exceeds the Howgrave-Graham threshold `N^(m * w)`:
`N ^ (m * w) < N ^ E_N * X ^ E_X`. -/
theorem coppersmith_inv_d_determinant_barrier {d m N X : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (t : ℕ) (hN : 2 ≤ N) (hX : N ≤ X ^ d) :
    N ^ (m * (d * m + t)) < N ^ coppersmithNExp d m * X ^ coppersmithXExp (d * m + t) := by
  set w := d * m + t
  set E_N := coppersmithNExp d m
  set E_X := coppersmithXExp w
  have hEN_le : E_N ≤ m * w := coppersmithNExp_le_mul d m t
  have hstrict : d * (m * w - E_N) < E_X := coppersmith_strict_exponent_barrier hd hm t
  have hX_ge2 : 2 ≤ X := by
    by_contra hlt
    have hX1 : X ≤ 1 := by omega
    have hpow : X ^ d ≤ 1 := by
      calc X ^ d ≤ 1 ^ d := Nat.pow_le_pow_left hX1 d
      _ = 1 := one_pow d
    omega
  have hlt_pow : N ^ (m * w - E_N) < X ^ E_X := by
    calc
      N ^ (m * w - E_N)
          ≤ (X ^ d) ^ (m * w - E_N) := Nat.pow_le_pow_left hX _
      _ = X ^ (d * (m * w - E_N)) := (pow_mul X d _).symm
      _ < X ^ E_X := Nat.pow_lt_pow_right (by omega : 1 < X) hstrict
  have hsplit : N ^ (m * w) = N ^ E_N * N ^ (m * w - E_N) := by
    rw [← pow_add, Nat.add_sub_of_le hEN_le]
  rw [hsplit]
  exact Nat.mul_lt_mul_of_pos_left hlt_pow (pow_pos (by omega : 0 < N) E_N)

/-- **Asymptotic Sharpness of the `N^(1/d)` Threshold (`t = 0`)**:
at `t = 0` (`2 ≤ d * m`), the achievable root-exponent ratio `(m - 1) / (d * m - 1)`
sits within `(d - 1) / (d * (d * m - 1))` of `1 / d` in `ℚ`. -/
theorem coppersmith_asymptotic_sharpness_rat {d m : ℕ} (hd : 1 ≤ d) (hdm : 2 ≤ d * m) :
    (1 : ℚ) / (d : ℚ) - ((m : ℚ) - 1) / ((d : ℚ) * (m : ℚ) - 1) =
      ((d : ℚ) - 1) / ((d : ℚ) * ((d : ℚ) * (m : ℚ) - 1)) := by
  have hd_ne : (d : ℚ) ≠ 0 := by positivity
  have hdm1 : (d : ℚ) * (m : ℚ) - 1 ≠ 0 := by
    have hq : (2 : ℚ) ≤ ((d * m : ℕ) : ℚ) := by exact_mod_cast hdm
    push_cast at hq
    linarith
  field_simp [hd_ne, hdm1]
  ring

/-- Exact ratio equality `(m * (d * m) - E_N) / E_X = (m - 1) / (d * m - 1)` in `ℚ` at `t = 0`. -/
theorem coppersmith_t0_exponent_ratio_rat {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    ((m * (d * m) - coppersmithNExp d m : ℕ) : ℚ) / (coppersmithXExp (d * m) : ℚ) =
      ((m : ℚ) - 1) / ((d : ℚ) * (m : ℚ) - 1) := by
  have hN := two_mul_coppersmithNExp d m
  have hX := two_mul_coppersmithXExp (d * m)
  have hEN_le : coppersmithNExp d m ≤ m * (d * m) := by
    simpa [add_zero] using coppersmithNExp_le_mul d m 0
  have hdm_ge2 : 2 ≤ d * m := by nlinarith
  have hEX_pos : 0 < coppersmithXExp (d * m) := by
    have h1 : 1 ≤ d * m - 1 := by omega
    have h2 : 2 ≤ d * m * (d * m - 1) := by
      calc
        2 ≤ d * m := hdm_ge2
        _ = d * m * 1 := (mul_one _).symm
        _ ≤ d * m * (d * m - 1) := Nat.mul_le_mul_left _ h1
    omega
  have hEX_ne : (coppersmithXExp (d * m) : ℚ) ≠ 0 := by positivity
  have hdm1_ne : (d : ℚ) * (m : ℚ) - 1 ≠ 0 := by
    have hq : (2 : ℚ) ≤ ((d * m : ℕ) : ℚ) := by exact_mod_cast hdm_ge2
    push_cast at hq
    linarith
  rw [div_eq_div_iff hEX_ne hdm1_ne]
  have hN_q : (2 : ℚ) * (coppersmithNExp d m : ℚ) = (d : ℚ) * (m : ℚ) * ((m : ℚ) + 1) := by
    exact_mod_cast hN
  have hX_q : (2 : ℚ) * (coppersmithXExp (d * m) : ℚ) = (d : ℚ) * (m : ℚ) * ((d : ℚ) * (m : ℚ) - 1) := by
    have h1 : 1 ≤ d * m := by omega
    have hcast : ((d * m - 1 : ℕ) : ℚ) = (d : ℚ) * (m : ℚ) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hX
  rw [Nat.cast_sub hEN_le, Nat.cast_mul, Nat.cast_mul]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0)
  calc
    2 * (((m : ℚ) * ((d : ℚ) * (m : ℚ)) - (coppersmithNExp d m : ℚ)) * ((d : ℚ) * (m : ℚ) - 1))
        = (2 * ((m : ℚ) * ((d : ℚ) * (m : ℚ))) - 2 * (coppersmithNExp d m : ℚ)) * ((d : ℚ) * (m : ℚ) - 1) := by ring
    _ = (2 * ((m : ℚ) * ((d : ℚ) * (m : ℚ))) - (d : ℚ) * (m : ℚ) * ((m : ℚ) + 1)) * ((d : ℚ) * (m : ℚ) - 1) := by rw [hN_q]
    _ = ((m : ℚ) - 1) * ((d : ℚ) * (m : ℚ) * ((d : ℚ) * (m : ℚ) - 1)) := by ring
    _ = ((m : ℚ) - 1) * (2 * (coppersmithXExp (d * m) : ℚ)) := by rw [hX_q]
    _ = 2 * (((m : ℚ) - 1) * (coppersmithXExp (d * m) : ℚ)) := by ring

end CoppersmithBarrier

end HowgraveGrahamCoppersmith
