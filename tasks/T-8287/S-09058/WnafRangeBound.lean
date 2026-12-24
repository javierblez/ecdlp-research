import Mathlib.Tactic

/-!
# T-8287 companion: w-NAF inductive value range bound

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R363`
proving `ECDLP.R363.H3`: by induction on `k ∈ ℕ`, any `k`-digit sequence
`d : ℕ → ℤ` with `|d i| ≤ H - 1` (for `1 ≤ H`) satisfies
`|∑_{i<k} d i * 2^i| ≤ (H - 1) * (2^k - 1)`.
-/

namespace ECDLP.R363

/-- Recursive radix-2 value of the first `k` digits (least significant first):
`binVal d k = ∑_{i=0}^{k-1} d i * 2^i`. -/
def binVal (d : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => binVal d k + d k * (2 : ℤ) ^ k

/-- Closed finite-sum presentation of `binVal`. -/
theorem binVal_eq_sum (d : ℕ → ℤ) (k : ℕ) :
    binVal d k = ∑ i ∈ Finset.range k, d i * (2 : ℤ) ^ i := by
  induction k with
  | zero => simp [binVal]
  | succ k ih =>
    rw [binVal, ih, Finset.sum_range_succ]

/-- **T-8287 target theorem `ECDLP.R363.H3`**: inductive symmetric range bound
for any `k`-digit sequence with `|d i| ≤ H - 1` (`1 ≤ H`). -/
theorem H3 (H : ℤ) (hH : 1 ≤ H) (d : ℕ → ℤ)
    (hbound : ∀ i, |d i| ≤ H - 1) (k : ℕ) :
    |binVal d k| ≤ (H - 1) * ((2 : ℤ) ^ k - 1) := by
  induction k with
  | zero => simp [binVal]
  | succ k ih =>
    have hpow_nonneg : 0 ≤ (2 : ℤ) ^ k := by positivity
    have hd : |d k| ≤ H - 1 := hbound k
    have hmul : |d k * (2 : ℤ) ^ k| ≤ (H - 1) * (2 : ℤ) ^ k := by
      rw [abs_mul, abs_of_nonneg hpow_nonneg]
      exact mul_le_mul_of_nonneg_right hd hpow_nonneg
    have hHm1 : 0 ≤ H - 1 := by linarith
    calc
      |binVal d (k + 1)|
          = |binVal d k + d k * (2 : ℤ) ^ k| := by rw [binVal]
      _ ≤ |binVal d k| + |d k * (2 : ℤ) ^ k| := abs_add_le _ _
      _ ≤ (H - 1) * ((2 : ℤ) ^ k - 1) + (H - 1) * (2 : ℤ) ^ k := by
          nlinarith
      _ = (H - 1) * ((2 : ℤ) ^ (k + 1) - 1) := by
          rw [pow_succ]
          ring

/-- Sum-form statement of `H3` directly over `∑ i ∈ Finset.range k`. -/
theorem H3_sum (H : ℤ) (hH : 1 ≤ H) (d : ℕ → ℤ)
    (hbound : ∀ i, |d i| ≤ H - 1) (k : ℕ) :
    |∑ i ∈ Finset.range k, d i * (2 : ℤ) ^ i| ≤ (H - 1) * ((2 : ℤ) ^ k - 1) := by
  rw [← binVal_eq_sum]
  exact H3 H hH d hbound k

/-- Sharpness: taking every digit at the extremal value `d i = H - 1` attains
the upper bound exactly. -/
theorem H3_attained (H : ℤ) (hH : 1 ≤ H) (k : ℕ) :
    |binVal (fun _ => H - 1) k| = (H - 1) * ((2 : ℤ) ^ k - 1) := by
  have hgeom : binVal (fun _ => H - 1) k =
      (H - 1) * ((2 : ℤ) ^ k - 1) := by
    induction k with
    | zero => simp [binVal]
    | succ k ih =>
      rw [binVal, ih, pow_succ]
      ring
  rw [hgeom, abs_of_nonneg]
  exact mul_nonneg (by linarith) (by
    have := one_le_pow₀ (show (1 : ℤ) ≤ 2 by norm_num) (n := k)
    linarith)

end ECDLP.R363
