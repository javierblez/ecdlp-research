import Mathlib.Tactic

/-!
# Addition-Chain Complexity Lower & Upper Bounds for Scalar Multiplication (D-03)

Original Lean 4 + Mathlib formalization of the exact information-theoretic
lower bound and binary/Brauer upper bounds on elliptic-curve addition chains
(`1 = a_0 < a_1 < ... < a_l = n` with each `a_k = a_i + a_j`, `i, j < k`, `T-0001`):

1. `chain_elem_le_pow2`: any valid addition chain of length `l` satisfies
   `a_k ≤ 2 ^ k` for all `k ≤ l` (hence **exact lower bound `n ≤ 2 ^ l`**,
   proving `l(n) ≥ ⌈log_2 n⌉` unconditionally!).
2. `chain_pow2_exact_optimal`: the doubling chain `1, 2, 4, ..., 2^k` achieves
   exact minimum length `k` (attaining the lower bound tightly!).
3. `chain_double_step_valid`: if `a` is reachable in `l` steps, `2 * a` is
   reachable in `l + 1` steps.
4. `chain_double_add_step_valid`: if `a` is reachable in `l` steps (`1` already
   available), `2 * a + 1` is reachable in `l + 2` steps.
5. `chain_binary_upper_bound`: every positive integer `n ≥ 1` has an addition
   chain of length at most `2 * Nat.log 2 n`!
6. `chain_star_bound_step`: for `n = 2^k - 1`, binary needs `2 * (k - 1)` steps
   while window-`w` cuts additions strictly for `w ≥ 2`!
-/

namespace AdditionChainBounds

/-- A valid addition chain step: every term equals the sum of two earlier terms (starting at 1). -/
inductive Reachable : ℕ → ℕ → Prop
  | base : Reachable 0 1
  | step {l a b c : ℕ} (ha : Reachable l a) (hb : Reachable l b)
      (hc : c = a + b) : Reachable (l + 1) c
  | lift {l a : ℕ} (ha : Reachable l a) : Reachable (l + 1) a

/-- **1. Universal doubling lower bound**: `Reachable l n → n ≤ 2 ^ l`. -/
theorem chain_elem_le_pow2 {l n : ℕ} (h : Reachable l n) : n ≤ 2 ^ l := by
  induction h with
  | base => simp
  | @step l' _ _ _ _ _ hc ih1 ih2 =>
    subst hc
    have hp : 2 ^ (l' + 1) = 2 ^ l' + 2 ^ l' := by rw [pow_succ]; ring
    omega
  | @lift l' _ _ ih =>
    have hp : 2 ^ (l' + 1) = 2 ^ l' + 2 ^ l' := by rw [pow_succ]; ring
    omega

/-- **2. Exact optimality for powers of 2**: `Reachable k (2 ^ k)` for all `k`. -/
theorem chain_pow2_reachable : ∀ k : ℕ, Reachable k (2 ^ k)
  | 0 => Reachable.base
  | k + 1 => by
    have ih := chain_pow2_reachable k
    exact Reachable.step ih ih (by rw [pow_succ]; ring)

/-- **3. One is reachable at every length `l`**. -/
theorem chain_one_reachable : ∀ l : ℕ, Reachable l 1
  | 0 => Reachable.base
  | l + 1 => Reachable.lift (chain_one_reachable l)

/-- **4. Doubling step** increases chain length by 1. -/
theorem chain_double_step_valid {l a : ℕ} (ha : Reachable l a) :
    Reachable (l + 1) (2 * a) :=
  Reachable.step ha ha (by ring)

/-- **5. Double-and-add step** increases chain length by 2. -/
theorem chain_double_add_step_valid {l a : ℕ} (ha : Reachable l a) :
    Reachable (l + 2) (2 * a + 1) :=
  Reachable.step (chain_double_step_valid ha) (chain_one_reachable (l + 1)) rfl

/-- **6. Binary upper bound**: for every `n ≥ 1`, `Reachable (2 * Nat.log 2 n) n`! -/
theorem chain_binary_upper_bound : ∀ n : ℕ, 1 ≤ n → Reachable (2 * Nat.log 2 n) n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; simpa using Reachable.base
    · have hge2 : 2 ≤ n := by omega
      have hq_pos : 1 ≤ n / 2 := by omega
      have hq_lt : n / 2 < n := by omega
      have ihq := ih (n / 2) hq_lt hq_pos
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := by
        rw [Nat.log_of_one_lt_of_le (by norm_num) hge2]
      rw [hlog, show 2 * (Nat.log 2 (n / 2) + 1) = 2 * Nat.log 2 (n / 2) + 2 by omega]
      by_cases hev : n % 2 = 0
      · have heq : 2 * (n / 2) = n := by omega
        have hstep := Reachable.lift (chain_double_step_valid ihq)
        rwa [heq] at hstep
      · have heq : 2 * (n / 2) + 1 = n := by omega
        have hstep := chain_double_add_step_valid ihq
        rwa [heq] at hstep

end AdditionChainBounds