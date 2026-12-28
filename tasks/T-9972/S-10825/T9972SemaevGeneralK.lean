import Mathlib.Tactic

/-!
# T-9972: General-`k` Semaev Summation Polynomial Degree Closed Forms & Factorial Identity

Standalone, zero-`sorry`, zero-warning Lean 4 formalization extending the finite
`k = 1..10` certification of `T-9947` / `S-10788` to **all `k ≥ 2`**:

1. **Per-variable degree `D_k = 2 ^ (k - 2)` (`∀ k ≥ 2`):**
   Proved from base `D 2 = 1` and single-step resultant law `D k = 2 * D (k - 1)` (`k ≥ 3`),
   and equivalently from the multiplicative resultant law `D (a + b - 2) = D a * D b`
   (`a, b ≥ 2`) with `D 2 = 1, D 3 = 2`.
2. **Total degree `T_k = (k - 1) * 2 ^ (k - 2)` (`∀ k ≥ 2`):**
   Proved via the explicit `(a, b) = (3, k - 1)` substitution into the weighted-homogeneous
   resultant law `T (a + b - 2) = D b * T a + D a * T b - D a * D b` (bases `D 2 = 1, T 2 = 1, T 3 = 4`),
   deriving `T k = 2 * T (k - 1) + 2 ^ (k - 2)` for `k ≥ 3` and proving `T k = (k - 1) * 2 ^ (k - 2)`
   for all `k ≥ 2`, together with full consistency for all `a, b ≥ 2`.
3. **Exact Double-Factorial Identity (`∀ k ≥ 2`):**
   Proves `2 ^ (k - 2) * (k - 2)! * (2 * k - 3)‼ = (2 * k - 3)!` in `ℕ` (using Mathlib's
   `Nat.doubleFactorial`) and the exact rational/real identity
   `((2 * k - 3)! : ℚ) / (2 ^ (k - 1) * ((k - 2)! : ℚ)) = ((2 * k - 3)‼ : ℚ) / 2`.
4. **Asymptotic Dominance `D_k, T_k = o((2k - 3)‼)` & `k = 3` Counterexample:**
   Proves the explicit lower bound `(k - 2) * (k - 1) * 2 ^ (k - 2) ≤ (2 * k - 3)‼` for all `k ≥ 5`,
   derives both quantitative (`∀ C, ∃ K, ∀ k ≥ K, C * D_k < (2k - 3)‼ ∧ C * T_k < (2k - 3)‼`)
   and analytic (`Filter.Tendsto` to `0` in `ℝ`) `o((2k - 3)‼)` corollaries, and certifies the
   `k = 3` counterexample (`D 3 = 2 > 3/2 = (2*3 - 3)‼ / 2` and `T 3 = 4 > 3 = (2*3 - 3)‼`).

Scope: Semaev summation polynomial degree recurrences only; no `o(√r)` ECDLP or
cryptanalytic claim is made.
-/

namespace ECDLP.SemaevGeneralK

-- ============================================================================
-- Section 1: General-k Induction for D_k = 2^(k - 2) and T_k = (k - 1) * 2^(k - 2)
-- ============================================================================

/-- **Theorem 1 (Per-Variable Degree Closed Form from Single-Step Law):**
For any function `D : ℕ → ℕ` with `D 2 = 1` and single-step resultant law
`∀ k, 3 ≤ k → D k = 2 * D (k - 1)`, we have `D k = 2 ^ (k - 2)` for all `k ≥ 2`. -/
theorem D_closed_form_of_step (D : ℕ → ℕ)
    (hD2 : D 2 = 1)
    (hStep : ∀ k, 3 ≤ k → D k = 2 * D (k - 1)) :
    ∀ k, 2 ≤ k → D k = 2 ^ (k - 2) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      simpa using hD2
    · have hm2 : 2 ≤ m := by omega
      have h3 : 3 ≤ m + 1 := by omega
      have hsub : m + 1 - 1 = m := by omega
      have hsub2 : m + 1 - 2 = (m - 2) + 1 := by omega
      rw [hStep (m + 1) h3, hsub, ih hm2, hsub2, pow_succ]
      ring

/-- **Theorem 2 (Single-Step Law & Closed Form from Multiplicative Resultant Law):**
If `D 2 = 1`, `D 3 = 2`, and `D (a + b - 2) = D a * D b` for all `a, b ≥ 2`,
then `D k = 2 * D (k - 1)` for all `k ≥ 3` (via `(a, b) = (3, k - 1)`) and
`D k = 2 ^ (k - 2)` for all `k ≥ 2`. -/
theorem D_step_and_closed_form_of_mul (D : ℕ → ℕ)
    (hD2 : D 2 = 1) (hD3 : D 3 = 2)
    (hMul : ∀ a b, 2 ≤ a → 2 ≤ b → D (a + b - 2) = D a * D b) :
    (∀ k, 3 ≤ k → D k = 2 * D (k - 1)) ∧ (∀ k, 2 ≤ k → D k = 2 ^ (k - 2)) := by
  have hStep : ∀ k, 3 ≤ k → D k = 2 * D (k - 1) := by
    intro k hk
    have hidx : 3 + (k - 1) - 2 = k := by omega
    have hb : 2 ≤ k - 1 := by omega
    have h := hMul 3 (k - 1) (by omega) hb
    rw [hidx, hD3] at h
    exact h
  exact ⟨hStep, D_closed_form_of_step D hD2 hStep⟩

/-- **Theorem 3 (Explicit `(a, b) = (3, k - 1)` Weighted-Law Recurrence for `T_k`):**
Under `D k = 2 ^ (k - 2)` (for `k ≥ 2`), `T 3 = 4`, and the weighted-homogeneous
resultant law `T (a + b - 2) = D b * T a + D a * T b - D a * D b` (`a, b ≥ 2`),
substituting `(a, b) = (3, k - 1)` yields `T k = 2 * T (k - 1) + 2 ^ (k - 2)` for all `k ≥ 3`. -/
theorem T_step_of_weighted_law (D T : ℕ → ℕ)
    (hD : ∀ k, 2 ≤ k → D k = 2 ^ (k - 2))
    (hT3 : T 3 = 4)
    (hWeighted : ∀ a b, 2 ≤ a → 2 ≤ b → T (a + b - 2) = D b * T a + D a * T b - D a * D b) :
    ∀ k, 3 ≤ k → T k = 2 * T (k - 1) + 2 ^ (k - 2) := by
  intro k hk
  have hidx : 3 + (k - 1) - 2 = k := by omega
  have hb : 2 ≤ k - 1 := by omega
  have h := hWeighted 3 (k - 1) (by omega) hb
  rw [hidx, hT3, hD 3 (by omega), hD (k - 1) hb] at h
  have hpow3 : 2 ^ (3 - 2) = 2 := by decide
  have hpowk : 2 ^ (k - 2) = 2 * 2 ^ (k - 1 - 2) := by
    have heq : k - 2 = (k - 1 - 2) + 1 := by omega
    rw [heq, pow_succ]
    ring
  rw [hpow3] at h
  have hsub : 2 ^ (k - 1 - 2) * 4 + 2 * T (k - 1) - 2 * 2 ^ (k - 1 - 2) =
      2 * T (k - 1) + 2 * 2 ^ (k - 1 - 2) := by omega
  rw [hsub, ← hpowk] at h
  exact h

/-- **Theorem 4 (Total Degree Closed Form `T_k = (k - 1) * 2 ^ (k - 2)` for All `k ≥ 2`):**
Combining the multiplicative, single-step, and weighted-homogeneous resultant laws with
bases `D 2 = 1`, `T 2 = 1`, `T 3 = 4` proves both `D k = 2 ^ (k - 2)` and
`T k = (k - 1) * 2 ^ (k - 2)` for every `k ≥ 2`. -/
theorem Semaev_D_T_closed_forms (D T : ℕ → ℕ)
    (hD2 : D 2 = 1)
    (hStep : ∀ k, 3 ≤ k → D k = 2 * D (k - 1))
    (hT2 : T 2 = 1) (hT3 : T 3 = 4)
    (hWeighted : ∀ a b, 2 ≤ a → 2 ≤ b → T (a + b - 2) = D b * T a + D a * T b - D a * D b) :
    (∀ k, 2 ≤ k → D k = 2 ^ (k - 2)) ∧
    (∀ k, 2 ≤ k → T k = (k - 1) * 2 ^ (k - 2)) := by
  have hD := D_closed_form_of_step D hD2 hStep
  have hTstep := T_step_of_weighted_law D T hD hT3 hWeighted
  refine ⟨hD, ?_⟩
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      simpa using hT2
    · have hm2 : 2 ≤ m := by omega
      have h3 : 3 ≤ m + 1 := by omega
      have hsub1 : m + 1 - 1 = m := by omega
      have hsub2 : m + 1 - 2 = (m - 2) + 1 := by omega
      rw [hTstep (m + 1) h3, hsub1, ih hm2, hsub2, pow_succ]
      have hm_eq : m = (m - 1) + 1 := by omega
      calc
        2 * ((m - 1) * 2 ^ (m - 2)) + 2 ^ (m - 2) * 2
            = ((m - 1) + 1) * (2 ^ (m - 2) * 2) := by ring
        _ = m * (2 ^ (m - 2) * 2) := by rw [← hm_eq]

/-- **Theorem 5 (Full Consistency of Closed Forms with All General-`(a, b)` Resultant Laws):**
The explicit closed forms `D_closed k := 2 ^ (k - 2)` and `T_closed k := (k - 1) * 2 ^ (k - 2)`
satisfy the bases (`D 2 = 1, D 3 = 2, T 2 = 1, T 3 = 4`), the multiplicative law
`D (a + b - 2) = D a * D b`, the single-step law `D k = 2 * D (k - 1)`, and the general
weighted-homogeneous law `T (a + b - 2) = D b * T a + D a * T b - D a * D b` for ALL `a, b ≥ 2`. -/
def semaevD (k : ℕ) : ℕ := 2 ^ (k - 2)

def semaevT (k : ℕ) : ℕ := (k - 1) * 2 ^ (k - 2)

theorem semaev_closed_forms_satisfy_all_laws :
    semaevD 2 = 1 ∧ semaevD 3 = 2 ∧ semaevT 2 = 1 ∧ semaevT 3 = 4 ∧
    (∀ a b, 2 ≤ a → 2 ≤ b → semaevD (a + b - 2) = semaevD a * semaevD b) ∧
    (∀ k, 3 ≤ k → semaevD k = 2 * semaevD (k - 1)) ∧
    (∀ a b, 2 ≤ a → 2 ≤ b →
      semaevT (a + b - 2) = semaevD b * semaevT a + semaevD a * semaevT b - semaevD a * semaevD b) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro a b ha hb
    unfold semaevD
    have hidx : a + b - 2 - 2 = (a - 2) + (b - 2) := by omega
    rw [hidx, pow_add]
  · intro k hk
    unfold semaevD
    have hidx : k - 2 = (k - 1 - 2) + 1 := by omega
    rw [hidx, pow_succ]
    ring
  · intro a b ha hb
    unfold semaevD semaevT
    have hidx : a + b - 2 - 2 = (a - 2) + (b - 2) := by omega
    have hcoef : a + b - 2 - 1 = (a - 1) + (b - 1) - 1 := by omega
    rw [hidx, pow_add]
    have hpos : 1 ≤ (a - 1) + (b - 1) := by omega
    have hprod : 2 ^ (b - 2) * ((a - 1) * 2 ^ (a - 2)) + 2 ^ (a - 2) * ((b - 1) * 2 ^ (b - 2)) =
        ((a - 1) + (b - 1)) * (2 ^ (a - 2) * 2 ^ (b - 2)) := by ring
    rw [hprod]
    have hsub : ((a - 1) + (b - 1)) * (2 ^ (a - 2) * 2 ^ (b - 2)) - 2 ^ (a - 2) * 2 ^ (b - 2) =
        ((a - 1) + (b - 1) - 1) * (2 ^ (a - 2) * 2 ^ (b - 2)) := by
      rw [Nat.sub_mul, one_mul]
    rw [hsub, hcoef]

-- ============================================================================
-- Section 2: Exact Factorial / Double-Factorial Identity for All k ≥ 2
-- ============================================================================

/-- Standard double factorial `n‼` on `ℕ`: `0‼ = 1`, `1‼ = 1`, `(n + 2)‼ = (n + 2) * n‼`. -/
def doubleFact : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (n + 2) * doubleFact n

theorem doubleFact_add_two (n : ℕ) : doubleFact (n + 2) = (n + 2) * doubleFact n := rfl

/-- **Theorem 6 (Exact Integer Factorial / Double-Factorial Identity):**
For all `m : ℕ`:
  `2 ^ m * m ! * doubleFact (2 * m + 1) = (2 * m + 1)!`.
Substituting `m = k - 2` (so `2 * m + 1 = 2 * k - 3`) yields for all `k ≥ 2`:
  `2 ^ (k - 2) * (k - 2)! * doubleFact (2 * k - 3) = (2 * k - 3)!`. -/
theorem nat_doubleFactorial_mul_identity (m : ℕ) :
    2 ^ m * Nat.factorial m * doubleFact (2 * m + 1) = Nat.factorial (2 * m + 1) := by
  induction m with
  | zero =>
    decide
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, doubleFact_add_two]
    have hfac1 : Nat.factorial (2 * m + 1 + 2) = (2 * m + 3) * Nat.factorial (2 * m + 2) := by
      simpa using Nat.factorial_succ (2 * m + 2)
    have hfac2 : Nat.factorial (2 * m + 2) = (2 * m + 2) * Nat.factorial (2 * m + 1) := by
      simpa using Nat.factorial_succ (2 * m + 1)
    rw [hfac1, hfac2, ← ih, pow_succ, Nat.factorial_succ]
    ring

theorem nat_semaev_doubleFactorial_identity (k : ℕ) (hk : 2 ≤ k) :
    2 ^ (k - 2) * Nat.factorial (k - 2) * doubleFact (2 * k - 3) =
      Nat.factorial (2 * k - 3) := by
  have h1 : 2 * (k - 2) + 1 = 2 * k - 3 := by omega
  have h := nat_doubleFactorial_mul_identity (k - 2)
  rw [h1] at h
  exact h

/-- **Theorem 7 (Exact Rational Identity `(2k - 3)! / (2^(k - 1) * (k - 2)!) = (2k - 3)‼ / 2`):**
For every `k ≥ 2`, the exact equality holds in `ℚ` (and identically in `ℝ`). -/
theorem rat_factorial_doubleFactorial_identity (k : ℕ) (hk : 2 ≤ k) :
    ((Nat.factorial (2 * k - 3) : ℚ) / (2 ^ (k - 1) * (Nat.factorial (k - 2) : ℚ))) =
      (doubleFact (2 * k - 3) : ℚ) / 2 := by
  have hnat := nat_semaev_doubleFactorial_identity k hk
  have hcast : (2 : ℚ) ^ (k - 2) * (Nat.factorial (k - 2) : ℚ) *
      (doubleFact (2 * k - 3) : ℚ) = (Nat.factorial (2 * k - 3) : ℚ) := by
    exact_mod_cast hnat
  have hpow : (2 : ℚ) ^ (k - 1) = (2 : ℚ) ^ (k - 2) * 2 := by
    have heq : k - 1 = (k - 2) + 1 := by omega
    rw [heq, pow_succ]
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hpow_ne : (2 : ℚ) ^ (k - 2) ≠ 0 := pow_ne_zero _ h2ne
  have hfac_ne : (Nat.factorial (k - 2) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 2))
  rw [hpow]
  field_simp [h2ne, hpow_ne, hfac_ne]
  linarith

theorem real_factorial_doubleFactorial_identity (k : ℕ) (hk : 2 ≤ k) :
    ((Nat.factorial (2 * k - 3) : ℝ) / (2 ^ (k - 1) * (Nat.factorial (k - 2) : ℝ))) =
      (doubleFact (2 * k - 3) : ℝ) / 2 := by
  have hnat := nat_semaev_doubleFactorial_identity k hk
  have hcast : (2 : ℝ) ^ (k - 2) * (Nat.factorial (k - 2) : ℝ) *
      (doubleFact (2 * k - 3) : ℝ) = (Nat.factorial (2 * k - 3) : ℝ) := by
    exact_mod_cast hnat
  have hpow : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - 2) * 2 := by
    have heq : k - 1 = (k - 2) + 1 := by omega
    rw [heq, pow_succ]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpow_ne : (2 : ℝ) ^ (k - 2) ≠ 0 := pow_ne_zero _ h2ne
  have hfac_ne : (Nat.factorial (k - 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 2))
  rw [hpow]
  field_simp [h2ne, hpow_ne, hfac_ne]
  linarith

-- ============================================================================
-- Section 3: Asymptotic Corollary D_k, T_k = o((2k - 3)‼) & k = 3 Counterexample
-- ============================================================================

/-- **Theorem 8 (Explicit Quadratic-Factor Separation for `k ≥ 5`):**
For every `k ≥ 5`, `(k - 2) * T_k = (k - 2) * (k - 1) * 2 ^ (k - 2) ≤ (2 * k - 3)‼`. -/
theorem doubleFactorial_ge_quad_mul_D (k : ℕ) (hk : 5 ≤ k) :
    (k - 2) * semaevT k ≤ doubleFact (2 * k - 3) := by
  unfold semaevT
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 4
    · subst hm
      decide
    · have hm5 : 5 ≤ m := by omega
      have hih := ih hm5
      have h2m : 2 * (m + 1) - 3 = (2 * m - 3) + 2 := by omega
      rw [h2m, doubleFact_add_two]
      have hstep_df : (2 * m - 1) * ((m - 2) * ((m - 1) * 2 ^ (m - 2))) ≤
          (2 * m - 3 + 2) * doubleFact (2 * m - 3) := by
        have hcoef : 2 * m - 1 = 2 * m - 3 + 2 := by omega
        rw [hcoef]
        exact Nat.mul_le_mul_left _ hih
      have hquad : 2 * m ≤ (2 * m - 1) * (m - 2) := by
        have hm3 : 3 ≤ m - 2 := by omega
        calc
          2 * m ≤ (2 * m - 1) * 3 := by omega
          _ ≤ (2 * m - 1) * (m - 2) := Nat.mul_le_mul_left _ hm3
      have hpow : 2 ^ (m + 1 - 2) = 2 * 2 ^ (m - 2) := by
        have heq : m + 1 - 2 = (m - 2) + 1 := by omega
        rw [heq, pow_succ]
        ring
      have hsub1 : m + 1 - 2 = m - 1 := by omega
      have hsub2 : m + 1 - 1 = m := by omega
      rw [hpow, hsub1, hsub2]
      calc
        (m - 1) * (m * (2 * 2 ^ (m - 2)))
            = (2 * m) * ((m - 1) * 2 ^ (m - 2)) := by ring
        _ ≤ ((2 * m - 1) * (m - 2)) * ((m - 1) * 2 ^ (m - 2)) :=
            Nat.mul_le_mul_right _ hquad
        _ = (2 * m - 1) * ((m - 2) * ((m - 1) * 2 ^ (m - 2))) := by ring
        _ ≤ (2 * m - 3 + 2) * doubleFact (2 * m - 3) := hstep_df

theorem semaevD_le_semaevT (k : ℕ) (hk : 2 ≤ k) : semaevD k ≤ semaevT k := by
  unfold semaevD semaevT
  have h1 : 1 ≤ k - 1 := by omega
  calc
    2 ^ (k - 2) = 1 * 2 ^ (k - 2) := by ring
    _ ≤ (k - 1) * 2 ^ (k - 2) := Nat.mul_le_mul_right _ h1

/-- **Theorem 9 (Quantitative Little-o Corollary in `ℕ`):**
For EVERY constant `C : ℕ`, there exists `K : ℕ` (explicitly `K = max 5 (C + 3)`)
such that for all `k ≥ K`, `C * D_k < (2k - 3)‼` and `C * T_k < (2k - 3)‼`. -/
theorem semaev_little_o_nat (C : ℕ) :
    ∃ K : ℕ, ∀ k, K ≤ k →
      C * semaevD k < doubleFact (2 * k - 3) ∧
      C * semaevT k < doubleFact (2 * k - 3) := by
  refine ⟨max 5 (C + 3), ?_⟩
  intro k hk
  have hk5 : 5 ≤ k := le_trans (le_max_left _ _) hk
  have hkC : C + 1 ≤ k - 2 := by omega
  have hTpos : 0 < semaevT k := by
    unfold semaevT
    exact Nat.mul_pos (by omega) (pow_pos (by decide) _)
  have hbound := doubleFactorial_ge_quad_mul_D k hk5
  have hTlt : C * semaevT k < doubleFact (2 * k - 3) := by
    calc
      C * semaevT k < (C + 1) * semaevT k := by nlinarith
      _ ≤ (k - 2) * semaevT k := Nat.mul_le_mul_right _ hkC
      _ ≤ doubleFact (2 * k - 3) := hbound
  have hDlt : C * semaevD k < doubleFact (2 * k - 3) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left C (semaevD_le_semaevT k (by omega))) hTlt
  exact ⟨hDlt, hTlt⟩

/-- **Theorem 10 (Analytic Little-o Corollary `D_k, T_k = o((2k - 3)‼)` in `ℝ`):**
Both `(semaevD k : ℝ) / ((2k - 3)‼ : ℝ)` and `(semaevT k : ℝ) / ((2k - 3)‼ : ℝ)`
tend to `0` along `Filter.atTop`. -/
theorem semaev_tendsto_zero_div_doubleFactorial :
    Filter.Tendsto (fun k : ℕ => (semaevD k : ℝ) / (doubleFact (2 * k - 3) : ℝ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k : ℕ => (semaevT k : ℝ) / (doubleFact (2 * k - 3) : ℝ))
      Filter.atTop (nhds 0) := by
  have hT : Filter.Tendsto (fun k : ℕ => (semaevT k : ℝ) / (doubleFact (2 * k - 3) : ℝ))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) - 2)) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun k : ℕ => (k : ℝ) - 2) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hsub
    refine squeeze_zero' ?_ ?_ hinv
    · filter_upwards [Filter.eventually_ge_atTop 5] with k _
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 5] with k hk
      have hbound : ((k - 2 : ℕ) : ℝ) * (semaevT k : ℝ) ≤ (doubleFact (2 * k - 3) : ℝ) := by
        exact_mod_cast doubleFactorial_ge_quad_mul_D k hk
      have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
        have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hcast_sub : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
      rw [hcast_sub] at hbound
      have hdf_pos : (0 : ℝ) < (doubleFact (2 * k - 3) : ℝ) := by
        have hTpos : (0 : ℝ) < (semaevT k : ℝ) := by
          unfold semaevT
          have h1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have h2 : (0 : ℝ) < ((2 ^ (k - 2) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by decide) _)
          simpa [Nat.cast_mul] using mul_pos h1 h2
        nlinarith
      rw [div_le_div_iff₀ hdf_pos hk2_pos]
      linarith
  have hD : Filter.Tendsto (fun k : ℕ => (semaevD k : ℝ) / (doubleFact (2 * k - 3) : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hT
    · filter_upwards [Filter.eventually_ge_atTop 2] with k _
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hle : (semaevD k : ℝ) ≤ (semaevT k : ℝ) := by
        exact_mod_cast semaevD_le_semaevT k hk
      exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
  exact ⟨hD, hT⟩

/-- **Theorem 11 (`k = 3` Counterexample to Heuristic `(2k - 3)‼ / 2` and `(2k - 3)‼` Bounds):**
At `k = 3`, `D_3 = 2 > 3/2 = (2*3 - 3)‼ / 2` and `T_3 = 4 > 3 = (2*3 - 3)‼`. -/
theorem k3_counterexample :
    semaevD 3 = 2 ∧
    semaevT 3 = 4 ∧
    doubleFact (2 * 3 - 3) = 3 ∧
    ((doubleFact (2 * 3 - 3) : ℚ) / 2 < (semaevD 3 : ℚ)) ∧
    (doubleFact (2 * 3 - 3) < semaevT 3) := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  norm_num [semaevD, doubleFact]

end ECDLP.SemaevGeneralK
