import Mathlib

/-!
# Chebyshev Polynomials (`T_n`, `U_n`) Trigonometric, Addition, Composition, & Pell Identities
# & Krull's Maximal Ideal Theorem (1929) in Standalone Lean 4 + Mathlib

Self-contained machine-checked formalization of Chebyshev orthogonal-polynomial identities
over arbitrary commutative rings plus Krull's Maximal Ideal Theorem:

1. **Chebyshev Polynomials of the First & Second Kind (`chebT`, `chebU`)** over ANY `[CommRing R]`:
   - `chebT_eval_cos`: `(chebT ℝ n).eval (Real.cos θ) = Real.cos (n * θ)` for all `n : ℕ, θ : ℝ`;
   - `chebT_bound_on_unit_interval`: `∀ x : ℝ, |x| ≤ 1 → |(chebT ℝ n).eval x| ≤ 1`;
   - `chebT_product_to_sum`: `chebT R (a + b) + chebT R (a - b) = 2 * chebT R a * chebT R b` (`b ≤ a`);
   - `chebT_comp_semigroup`: **`(chebT R m).comp (chebT R n) = chebT R (m * n)`**;
   - `cheb_pell_identity`: **`(chebT R (n + 1)) ^ 2 - (Polynomial.X ^ 2 - 1) * (chebU R n) ^ 2 = 1`**!

2. **Krull's Maximal Ideal Theorem (Krull 1929)** (`krull_maximal_ideal_theorem`):
   in ANY commutative ring `R`, every proper ideal `I ≠ ⊤` lies in a maximal ideal `M`, and
   every non-unit `x : R` belongs to some maximal ideal `M`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace ChebyshevKrull

/-! ### Section 1: Chebyshev Polynomials (`T_n`, `U_n`) over Arbitrary Commutative Rings -/

/-- Chebyshev polynomial of the first kind `T_n` over any commutative ring `R`. -/
noncomputable def chebT (R : Type*) [CommRing R] : ℕ → Polynomial R
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => 2 * Polynomial.X * chebT R (n + 1) - chebT R n

/-- Chebyshev polynomial of the second kind `U_n` over any commutative ring `R`. -/
noncomputable def chebU (R : Type*) [CommRing R] : ℕ → Polynomial R
  | 0 => 1
  | 1 => 2 * Polynomial.X
  | n + 2 => 2 * Polynomial.X * chebU R (n + 1) - chebU R n

/-- **Chebyshev Trigonometric Identity**: `(chebT ℝ n).eval (Real.cos θ) = Real.cos (n * θ)`. -/
theorem chebT_eval_cos (θ : ℝ) :
    ∀ n : ℕ, (chebT ℝ n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 => simp [chebT]
      | 1 => simp [chebT]
      | k + 2 =>
          simp only [chebT, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
                     Polynomial.eval_X]
          rw [ih (k + 1) (by omega), ih k (by omega)]
          have h1 : (((k + 2 : ℕ) : ℝ) * θ) = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
          have h2 : ((k : ℝ) * θ) = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
          rw [h1, h2, Real.cos_add, Real.cos_sub]
          ring

/-- **Chebyshev Equioscillation Uniform Bound on `[-1, 1]`**:
    for EVERY `n : ℕ` and `x ∈ [-1, 1]`, **`|(chebT ℝ n).eval x| ≤ 1`**! -/
theorem chebT_bound_on_unit_interval (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    |(chebT ℝ n).eval x| ≤ 1 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  rw [← hcos, chebT_eval_cos]
  exact Real.abs_cos_le_one _

/-- **Chebyshev Product-to-Sum Identity**:
    over ANY `[CommRing R]`, for all `a, b : ℕ` with `b ≤ a`:
    `chebT R (a + b) + chebT R (a - b) = 2 * chebT R a * chebT R b`. -/
theorem chebT_product_to_sum {R : Type*} [CommRing R] :
    ∀ (b a : ℕ), b ≤ a → chebT R (a + b) + chebT R (a - b) = 2 * chebT R a * chebT R b := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
      intro a hba
      match b with
      | 0 => simp [chebT]; ring
      | 1 =>
          cases a with
          | zero => omega
          | succ k =>
              simp only [chebT]
              have h2 : k + 1 - 1 = k := rfl
              rw [h2]
              ring
      | k + 2 =>
          have hk1 : k + 1 ≤ a := by omega
          have hk0 : k ≤ a := by omega
          have hstep1 := ih (k + 1) (by omega) a hk1
          have hstep0 := ih k (by omega) a hk0
          have hadd : chebT R (a + (k + 2)) =
              2 * Polynomial.X * chebT R (a + (k + 1)) - chebT R (a + k) := by
            have : a + (k + 2) = (a + k) + 2 := by omega
            rw [this]; rfl
          have hsub : chebT R (a - k) =
              2 * Polynomial.X * chebT R (a - (k + 1)) - chebT R (a - (k + 2)) := by
            have h1 : a - k = (a - (k + 2)) + 2 := by omega
            have h2 : a - (k + 1) = (a - (k + 2)) + 1 := by omega
            rw [h1, h2]; rfl
          have hTb : chebT R (k + 2) = 2 * Polynomial.X * chebT R (k + 1) - chebT R k := rfl
          rw [hadd, hTb]
          linear_combination 2 * Polynomial.X * hstep1 - hstep0 + hsub

/-- **Chebyshev Composition Semigroup Theorem**:
    over ANY `[CommRing R]` and ALL `m, n : ℕ`:
    **`(chebT R m).comp (chebT R n) = chebT R (m * n)`**! -/
theorem chebT_comp_semigroup {R : Type*} [CommRing R] (n : ℕ) :
    ∀ m : ℕ, (chebT R m).comp (chebT R n) = chebT R (m * n) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      match m with
      | 0 => simp [chebT]
      | 1 => simp [chebT]
      | k + 2 =>
          have hrec : chebT R (k + 2) = 2 * Polynomial.X * chebT R (k + 1) - chebT R k := rfl
          rw [hrec, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
              Polynomial.ofNat_comp, Polynomial.X_comp,
              ih (k + 1) (by omega), ih k (by omega)]
          have hps := chebT_product_to_sum (R := R) n ((k + 1) * n) (Nat.le_mul_of_pos_left n (by omega))
          have h1 : (k + 1) * n + n = (k + 2) * n := by ring
          have h2 : (k + 1) * n - n = k * n := by
            have : (k + 1) * n = k * n + n := by ring
            omega
          rw [h1, h2] at hps
          linear_combination -hps

/-- **Chebyshev Coupled Recurrence & Polynomial Pell Equation**:
    over ANY `[CommRing R]` and ALL `n : ℕ`:
    1. `chebT R (n + 2) = Polynomial.X * chebT R (n + 1) + (Polynomial.X ^ 2 - 1) * chebU R n`,
    2. `chebU R (n + 1) = chebT R (n + 1) + Polynomial.X * chebU R n`, AND
    3. **`(chebT R (n + 1)) ^ 2 - (Polynomial.X ^ 2 - 1) * (chebU R n) ^ 2 = 1`**! -/
theorem cheb_pell_identity {R : Type*} [CommRing R] :
    ∀ n : ℕ,
      chebT R (n + 2) = Polynomial.X * chebT R (n + 1) + (Polynomial.X ^ 2 - 1) * chebU R n ∧
      chebU R (n + 1) = chebT R (n + 1) + Polynomial.X * chebU R n ∧
      (chebT R (n + 1)) ^ 2 - (Polynomial.X ^ 2 - 1) * (chebU R n) ^ 2 = 1 := by
  intro n
  induction n with
  | zero =>
      simp only [chebT, chebU]
      refine ⟨by ring, by ring, by ring⟩
  | succ k ih =>
      rcases ih with ⟨hA, hB, hC⟩
      have hT_rec : chebT R (k + 3) = 2 * Polynomial.X * chebT R (k + 2) - chebT R (k + 1) := rfl
      have hU_rec : chebU R (k + 2) = 2 * Polynomial.X * chebU R (k + 1) - chebU R k := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hT_rec, hA, hB]; ring
      · rw [hU_rec, hA, hB]; ring
      · rw [hA, hB]; linear_combination hC

/-! ### Section 2: Krull's Maximal Ideal Theorem (1929) -/

/-- **Krull's Maximal Ideal Theorem (1929)**:
    in ANY commutative ring `R`:
    1. Every proper ideal `I ≠ ⊤` is contained in a maximal ideal `M` (`I ≤ M ∧ M.IsMaximal`);
    2. Every non-unit `x : R` belongs to some maximal ideal `M` (`x ∈ M ∧ M.IsMaximal`)! -/
theorem krull_maximal_ideal_theorem {R : Type*} [CommRing R] :
    (∀ I : Ideal R, I ≠ ⊤ → ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M) ∧
    (∀ x : R, ¬ IsUnit x → ∃ M : Ideal R, M.IsMaximal ∧ x ∈ M) := by
  refine ⟨fun I hI => Ideal.exists_le_maximal I hI, fun x hx => ?_⟩
  have hne : Ideal.span ({x} : Set R) ≠ ⊤ := by
    intro htop
    exact hx (Ideal.span_singleton_eq_top.mp htop)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({x} : Set R)) hne
  exact ⟨M, hM, hle (Ideal.subset_span (Set.mem_singleton x))⟩

end ChebyshevKrull
