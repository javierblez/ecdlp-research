import Mathlib.Tactic

/-!
# T-8271: Balanced Ternary {-1, 0, 1} Inductive Symmetric Range Bound

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R395J0`:
1. `H3` — proves by induction on `k : ℕ` that any `k`-trit balanced ternary vector
   `d_i ∈ {-1, 0, 1}` satisfies `-(3^k - 1) ≤ 2 * ternVal d k ≤ 3^k - 1`.
2. `H3_finset_sum` — equivalent statement using `∑ i ∈ Finset.range k, d i * 3 ^ i`.
3. `ternVal_unique` — proves uniqueness (injectivity) of balanced ternary
   representation on `{-1, 0, 1}^k` using `H3`.
4. `triple_and_add_step` — exact Horner triple-and-add step in any `AddCommGroup G`.
5. `balanced_ternary_256bit_bound` — concrete 163-trit coverage of all 256-bit scalars
   (`2 * 2^256 ≤ 3^163 - 1`, sharp since `3^162 - 1 < 2 * 2^256`).
-/

namespace ECDLP.R395J0

/-- Recursive value of the first `k` balanced-ternary trits `∑_{i=0}^{k-1} d i * 3^i`. -/
def ternVal (d : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => ternVal d k + d k * (3 : ℤ) ^ k

/-- Equivalence between `ternVal d k` and `∑ i ∈ Finset.range k, d i * 3 ^ i`. -/
theorem ternVal_eq_finset_sum (d : ℕ → ℤ) (k : ℕ) :
    ternVal d k = ∑ i ∈ Finset.range k, d i * (3 : ℤ) ^ i := by
  induction k with
  | zero => simp [ternVal]
  | succ k ih =>
    rw [ternVal, Finset.sum_range_succ, ih]

/-- **T-8271 target theorem `ECDLP.R395J0.H3`**: inductive symmetric range bound
`-(3^k - 1) ≤ 2 * ∑_{i=0}^{k-1} d_i 3^i ≤ 3^k - 1` for `d_i ∈ {-1, 0, 1}`. -/
theorem H3 (d : ℕ → ℤ) (k : ℕ)
    (hd : ∀ i, i < k → d i = -1 ∨ d i = 0 ∨ d i = 1) :
    -((3 : ℤ) ^ k - 1) ≤ 2 * ternVal d k ∧ 2 * ternVal d k ≤ (3 : ℤ) ^ k - 1 := by
  induction k with
  | zero =>
    simp [ternVal]
  | succ k ih =>
    have hprev : -((3 : ℤ) ^ k - 1) ≤ 2 * ternVal d k ∧ 2 * ternVal d k ≤ (3 : ℤ) ^ k - 1 :=
      ih (fun i hi => hd i (Nat.lt_succ_of_lt hi))
    have hk : d k = -1 ∨ d k = 0 ∨ d k = 1 := hd k (Nat.lt_succ_self k)
    have hpow : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by ring
    have hpos : (0 : ℤ) ≤ (3 : ℤ) ^ k := by positivity
    rw [ternVal, hpow]
    rcases hk with hneg | hzero | hpos1
    · rw [hneg]; constructor <;> linarith
    · rw [hzero]; constructor <;> linarith
    · rw [hpos1]; constructor <;> linarith

/-- Explicit `Finset.range` sum statement of `H3`. -/
theorem H3_finset_sum (d : ℕ → ℤ) (k : ℕ)
    (hd : ∀ i, i < k → d i = -1 ∨ d i = 0 ∨ d i = 1) :
    -((3 : ℤ) ^ k - 1) ≤ 2 * (∑ i ∈ Finset.range k, d i * (3 : ℤ) ^ i) ∧
    2 * (∑ i ∈ Finset.range k, d i * (3 : ℤ) ^ i) ≤ (3 : ℤ) ^ k - 1 := by
  rw [← ternVal_eq_finset_sum]
  exact H3 d k hd

/-- Uniqueness of balanced ternary representations on `{-1, 0, 1}^k`:
two valid `k`-trit vectors with equal `ternVal` agree on every index `i < k`. -/
theorem ternVal_unique (d1 d2 : ℕ → ℤ) (k : ℕ)
    (h1 : ∀ i, i < k → d1 i = -1 ∨ d1 i = 0 ∨ d1 i = 1)
    (h2 : ∀ i, i < k → d2 i = -1 ∨ d2 i = 0 ∨ d2 i = 1)
    (heq : ternVal d1 k = ternVal d2 k) :
    ∀ i, i < k → d1 i = d2 i := by
  induction k with
  | zero =>
    intro i hi
    omega
  | succ k ih =>
    have hb1 := H3 d1 k (fun i hi => h1 i (Nat.lt_succ_of_lt hi))
    have hb2 := H3 d2 k (fun i hi => h2 i (Nat.lt_succ_of_lt hi))
    have hk1 := h1 k (Nat.lt_succ_self k)
    have hk2 := h2 k (Nat.lt_succ_self k)
    have hstep : ternVal d1 k + d1 k * (3 : ℤ) ^ k = ternVal d2 k + d2 k * (3 : ℤ) ^ k := by
      simpa [ternVal] using heq
    have hpow : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
    have htop : d1 k = d2 k := by
      rcases hk1 with a | a | a <;> rcases hk2 with b | b | b <;>
        rw [a, b] at hstep ⊢ <;> first | rfl | linarith
    have hprev_eq : ternVal d1 k = ternVal d2 k := by
      rw [htop] at hstep
      linarith
    have hprev_all := ih
      (fun i hi => h1 i (Nat.lt_succ_of_lt hi))
      (fun i hi => h2 i (Nat.lt_succ_of_lt hi))
      hprev_eq
    intro i hi
    by_cases hlt : i < k
    · exact hprev_all i hlt
    · have hik : i = k := by omega
      rw [hik]
      exact htop

/-- Horner triple-and-add step correctness in any additive commutative group `G`. -/
theorem triple_and_add_step {G : Type*} [AddCommGroup G] (P : G) (acc dig : ℤ) :
    (3 : ℤ) • (acc • P) + dig • P = (3 * acc + dig) • P := by
  rw [smul_smul, ← add_zsmul]

/-- Sharp 163-trit coverage of all 256-bit scalars:
`3^162 - 1 < 2 * 2^256 ≤ 3^163 - 1`. -/
theorem balanced_ternary_256bit_bound :
    (3 : ℤ) ^ 162 - 1 < 2 * (2 : ℤ) ^ 256 ∧
    2 * (2 : ℤ) ^ 256 ≤ (3 : ℤ) ^ 163 - 1 := by
  constructor <;> norm_num

end ECDLP.R395J0
