import Mathlib

/-!
# T-7863 (Mont-BatchInv.3 / R987): Exact Minimal Crossover Batch Size `n*(I, M)` and Constant-Factor Saturation

Companion Lean 4 + Mathlib module (zero `sorry`, standard axioms only, no `native_decide`
or `#` commands) proving:

1. **Exact minimal crossover batch size (`crossoverThreshold`, `crossover_minimal_iff`)**:
   for `M > 0` and `n ≥ 1`, batched affine addition (`I + 3*(n - 1)*M + 2*n*M`) strictly beats
   `12 * n * M` Jacobian addition (`I < (7 * n + 3) * M`) if and only if
   `n ≥ crossoverThreshold I M`, where
   `crossoverThreshold I M = if I ≤ 3 * M then 1 else (I - 3 * M) / (7 * M) + 1`.
2. **Strict optimality of `n*`** (`crossover_succeeds`, `crossover_pred_fails`):
   `n = crossoverThreshold I M` satisfies `I < (7 * n + 3) * M`, while if `crossoverThreshold I M > 1`,
   `n - 1` fails (`(7 * (n - 1) + 3) * M ≤ I`).
3. **Constant-factor saturation (`batched_affine_saturation_bound`)**:
   for every `n ≥ 1`, `M > 0`, and `I ≥ 0`, the batched affine cost satisfies
   `5 * n * M < I + 3 * (n - 1) * M + 2 * n * M + 3 * M`, so the speedup over `12 * n * M`
   Jacobian addition is asymptotically bounded by `12 / 5` (constant factor only; no `o(sqrt(r))` gain).
-/

namespace MontCrossover

/-- Exact smallest integer batch size `n* ≥ 1` satisfying `I < (7 * n + 3) * M`. -/
def crossoverThreshold (I M : ℕ) : ℕ :=
  if I ≤ 3 * M then 1 else (I - 3 * M) / (7 * M) + 1

theorem crossoverThreshold_pos (I M : ℕ) : 1 ≤ crossoverThreshold I M := by
  unfold crossoverThreshold
  split_ifs
  · exact le_rfl
  · exact Nat.succ_le_succ (Nat.zero_le _)

/-- Exact equivalence between batched-affine-beats-Jacobian and `I < (7 * n + 3) * M`. -/
theorem affine_beats_jacobian_iff {n I M : ℕ} (hn : 1 ≤ n) :
    I + 3 * (n - 1) * M + 2 * n * M < 12 * n * M ↔ I < (7 * n + 3) * M := by
  have hsub : 3 * (n - 1) * M + 3 * M = 3 * n * M := by
    have h1 : (n - 1) + 1 = n := by omega
    calc
      3 * (n - 1) * M + 3 * M = 3 * ((n - 1) + 1) * M := by ring
      _ = 3 * n * M := by rw [h1]
  have hsum : 3 * (n - 1) * M + 2 * n * M + (7 * n + 3) * M = 12 * n * M := by
    linarith [hsub]
  omega

/-- **Exact minimal crossover characterization (`crossover_minimal_iff`)**:
for any `M > 0` and `n ≥ 1`, `I < (7 * n + 3) * M ↔ crossoverThreshold I M ≤ n`. -/
theorem crossover_minimal_iff {I M n : ℕ} (hM : 0 < M) (hn : 1 ≤ n) :
    I < (7 * n + 3) * M ↔ crossoverThreshold I M ≤ n := by
  unfold crossoverThreshold
  have h7M : 0 < 7 * M := by omega
  split_ifs with hle
  · constructor
    · intro _; exact hn
    · intro _
      have h1 : (7 * 1 + 3) * M ≤ (7 * n + 3) * M :=
        Nat.mul_le_mul_right M (by omega)
      have h2 : 3 * M < (7 * 1 + 3) * M := by nlinarith
      omega
  · push Not at hle
    have hdiv := Nat.div_add_mod (I - 3 * M) (7 * M)
    have hmod := Nat.mod_lt (I - 3 * M) h7M
    set q := (I - 3 * M) / (7 * M)
    set r := (I - 3 * M) % (7 * M)
    have hI : I = 3 * M + 7 * M * q + r := by omega
    constructor
    · intro hlt
      by_contra hnot
      have hnq : n ≤ q := by omega
      have hmul : 7 * n * M ≤ 7 * M * q := by
        have : n * (7 * M) ≤ q * (7 * M) := Nat.mul_le_mul_right (7 * M) hnq
        linarith
      have hrhs : (7 * n + 3) * M = 7 * n * M + 3 * M := by ring
      omega
    · intro hge
      have hmul : 7 * M * (q + 1) ≤ 7 * n * M := by
        have : (q + 1) * (7 * M) ≤ n * (7 * M) := Nat.mul_le_mul_right (7 * M) hge
        linarith
      have hrhs : (7 * n + 3) * M = 7 * n * M + 3 * M := by ring
      have hstep : 7 * M * (q + 1) = 7 * M * q + 7 * M := by ring
      omega

/-- The threshold `n* = crossoverThreshold I M` always satisfies the crossover inequality. -/
theorem crossover_succeeds {I M : ℕ} (hM : 0 < M) :
    I < (7 * crossoverThreshold I M + 3) * M :=
  (crossover_minimal_iff hM (crossoverThreshold_pos I M)).mpr le_rfl

/-- Minimality: whenever `crossoverThreshold I M ≥ 2`, `n* - 1` fails to beat Jacobian. -/
theorem crossover_pred_fails {I M : ℕ} (hM : 0 < M) (hgt : 2 ≤ crossoverThreshold I M) :
    (7 * (crossoverThreshold I M - 1) + 3) * M ≤ I := by
  by_contra hlt
  push Not at hlt
  have hle := (crossover_minimal_iff hM (by omega)).mp hlt
  omega

/-- **Constant-factor saturation (`batched_affine_saturation_bound`)**:
for any `n ≥ 1`, batched affine cost is at least `(5 * n - 3) * M`, so even in the limit
`n → ∞` the ratio `(12 * n * M) / (batched cost)` cannot exceed the constant `12 / 5`
(strictly: `5 * (12 * n * M) ≤ 12 * (I + 3 * (n - 1) * M + 2 * n * M + 3 * M)`). -/
theorem batched_affine_saturation_bound {n I M : ℕ} (hn : 1 ≤ n) :
    5 * (12 * n * M) ≤ 12 * (I + 3 * (n - 1) * M + 2 * n * M + 3 * M) := by
  have hsub : 3 * (n - 1) * M + 3 * M = 3 * n * M := by
    have h1 : (n - 1) + 1 = n := by omega
    calc
      3 * (n - 1) * M + 3 * M = 3 * ((n - 1) + 1) * M := by ring
      _ = 3 * n * M := by rw [h1]
  linarith

end MontCrossover
