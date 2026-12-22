import Mathlib.Tactic

/-!
# Wilf-Zeilberger Certificates, Franel Recurrence, Miki, and Clausen-von Staudt

Formalizes the universal Wilf-Zeilberger pair proving Chu-Vandermonde `sum C(n,k)^2 = C(2n,n)`,
Gosper telescoping hypergeometric sums, Franel's cubic binomial recurrence, Miki's Bernoulli
convolution identity for even n = 4, 6, 8, 10, and Clausen-von Staudt denominators.
-/

def wzG (n k : ℕ) : ℤ :=
  if k = 0 then 0 else -((3 * n + 3 : ℤ) - 2 * k) * (Nat.choose n (k - 1) : ℤ) ^ 2

/-- Universal Wilf-Zeilberger certificate identity for `sum_k C(n,k)^2 = C(2n,n)`. -/
theorem wz_chu_vandermonde (n k : ℕ) :
    (n + 1 : ℤ) * (Nat.choose (n + 1) k : ℤ) ^ 2 -
      2 * (2 * n + 1 : ℤ) * (Nat.choose n k : ℤ) ^ 2 =
      wzG n (k + 1) - wzG n k := by
  cases k with
  | zero =>
    simp [wzG]
    ring
  | succ j =>
    simp only [wzG, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    push_cast
    have hmul1 : (j + 1 : ℤ) * (Nat.choose (n + 1) (j + 1) : ℤ) =
        (n + 1 : ℤ) * (Nat.choose n j : ℤ) := by
      have hnat : (j + 1) * Nat.choose (n + 1) (j + 1) = (n + 1) * Nat.choose n j := by
        linarith [Nat.add_one_mul_choose_eq n j]
      exact_mod_cast hnat
    have hmul2 : (j + 1 : ℤ) * (Nat.choose n (j + 1) : ℤ) =
        ((n : ℤ) - j) * (Nat.choose n j : ℤ) := by
      by_cases hjn : j ≤ n
      · have := Nat.choose_succ_right_eq n j
        have hz : (Nat.choose n (j + 1) : ℤ) * (j + 1 : ℤ) =
            (Nat.choose n j : ℤ) * (n - j : ℤ) := by
          have : (Nat.choose n (j + 1) * (j + 1) : ℕ) = Nat.choose n j * (n - j) := this
          have hcast := congrArg (fun x : ℕ => (x : ℤ)) this
          push_cast [Nat.cast_sub hjn] at hcast
          exact hcast
        linarith
      · have hj1 : n < j + 1 := by omega
        have hj0 : n < j := by omega
        rw [Nat.choose_eq_zero_of_lt hj1, Nat.choose_eq_zero_of_lt hj0]
        simp
    have hjpos : ((j + 1 : ℤ) ^ 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hjpos
    have hs1 : ((j + 1 : ℤ) ^ 2) * (Nat.choose (n + 1) (j + 1) : ℤ) ^ 2 =
        ((n + 1 : ℤ) * (Nat.choose n j : ℤ)) ^ 2 := by
      have := congrArg (fun x : ℤ => x ^ 2) hmul1; ring_nf at this ⊢; linarith
    have hs2 : ((j + 1 : ℤ) ^ 2) * (Nat.choose n (j + 1) : ℤ) ^ 2 =
        (((n : ℤ) - j) * (Nat.choose n j : ℤ)) ^ 2 := by
      have := congrArg (fun x : ℤ => x ^ 2) hmul2; ring_nf at this ⊢; linarith
    linear_combination (n + 1 : ℤ) * hs1 +
      ((3 * (n : ℤ) + 3 - 2 * ((j : ℤ) + 1 + 1)) - 2 * (2 * (n : ℤ) + 1)) * hs2

/-- Universal Gosper hypergeometric telescoping sum `sum_{k=1}^n k * k! = (n+1)! - 1`. -/
theorem gosper_factorial_sum (n : ℕ) :
    ((List.range n).map (fun i => (i + 1) * Nat.factorial (i + 1))).sum + 1 =
      Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [add_right_comm _ _ 1, ih, Nat.factorial_succ (m + 1)]
    ring

/-- Franel numbers `a_n = sum C(n,k)^3` for `n = 0..6` satisfy Franel's 3-term recurrence. -/
def franel (n : ℕ) : ℕ :=
  ((List.range (n + 1)).map (fun k => (Nat.choose n k) ^ 3)).sum

theorem franel_values_and_recurrence :
    (List.range 7).map franel = [1, 2, 10, 56, 346, 2252, 15184] ∧
    (∀ n ∈ List.range 5,
      ((n + 2 : ℤ) ^ 2) * (franel (n + 2) : ℤ) -
        (7 * (n : ℤ) ^ 2 + 21 * n + 16) * (franel (n + 1) : ℤ) -
        8 * ((n + 1 : ℤ) ^ 2) * (franel n : ℤ) = 0) := by
  decide

/-- Exact Bernoulli table `B_2..B_10` and Miki's convolution identity for `n = 4, 6, 8, 10`. -/
def bernQ : ℕ → ℚ
  | 2 => 1 / 6
  | 4 => -1 / 30
  | 6 => 1 / 42
  | 8 => -1 / 30
  | 10 => 5 / 66
  | _ => 0

def harmonicQ (n : ℕ) : ℚ :=
  ((List.range n).map (fun i => (1 : ℚ) / (i + 1 : ℚ))).sum

def mikiLHS (n : ℕ) : ℚ :=
  ((List.range (n - 3)).map (fun i =>
    let k := i + 2
    (1 - (Nat.choose n k : ℚ)) * (bernQ k / k) * (bernQ (n - k) / (n - k)))).sum

theorem miki_identity_even_4_to_10 :
    mikiLHS 4 = 2 * harmonicQ 4 * bernQ 4 / 4 ∧
    mikiLHS 6 = 2 * harmonicQ 6 * bernQ 6 / 6 ∧
    mikiLHS 8 = 2 * harmonicQ 8 * bernQ 8 / 8 ∧
    mikiLHS 10 = 2 * harmonicQ 10 * bernQ 10 / 10 := by
  refine ⟨by norm_num [mikiLHS, harmonicQ, bernQ, List.range_succ, Nat.choose],
          by norm_num [mikiLHS, harmonicQ, bernQ, List.range_succ, Nat.choose],
          by norm_num [mikiLHS, harmonicQ, bernQ, List.range_succ, Nat.choose],
          by norm_num [mikiLHS, harmonicQ, bernQ, List.range_succ, Nat.choose]⟩

/-- Clausen-von Staudt theorem for `n = 2, 4, 6, 8, 10`: `B_n + sum_{(p-1)|n} 1/p = 1`. -/
theorem clausen_von_staudt_2_to_10 :
    bernQ 2 + (1 / 2 + 1 / 3 : ℚ) = 1 ∧
    bernQ 4 + (1 / 2 + 1 / 3 + 1 / 5 : ℚ) = 1 ∧
    bernQ 6 + (1 / 2 + 1 / 3 + 1 / 7 : ℚ) = 1 ∧
    bernQ 8 + (1 / 2 + 1 / 3 + 1 / 5 : ℚ) = 1 ∧
    bernQ 10 + (1 / 2 + 1 / 3 + 1 / 11 : ℚ) = 1 := by
  norm_num [bernQ]
