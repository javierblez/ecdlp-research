import Mathlib

/-!
# FRI (ICALP 2018) Reed-Solomon Low-Degree Folding &
# BaseFold (CRYPTO 2024) Foldable Linear Codes + Multilinear-FRI Equivalence

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **FRI (Ben-Sasson-Bentov-Horesh-Riabzev, ICALP 2018) Even-Odd Split & 2-to-1 Coset Folding**:
   - Exact even-odd polynomial decomposition `fri_even_odd_decomp`: `P(x) = P_even(x^2) + x * P_odd(x^2)`.
   - Exact 2-to-1 coset folding identity `fri_fold_coset_eval_exact`:
     `(friFold α P).eval (x^2) = (P(x) + P(-x))/2 + α * (P(x) - P(-x))/(2*x)`.
   - Exact degree halving `fri_fold_natDegree_le`: `P.natDegree < 2 * d → (friFold α P).natDegree < d`
     (and `k`-round iterated halving `friFoldIter_const` reaching `natDegree = 0` after `k` rounds!).
   - Exact single-coset colinearity soundness `fri_coset_soundness_le` (`≤ 1 / |F|` in `ℚ`).
2. **BaseFold (Zeilberger-Chen-Fisch, CRYPTO 2024) Foldable Linear Codes & Multilinear Coupling**:
   - Recursive foldable-code encoder `baseFoldEnc` with arbitrary nonzero twiddle factors `T_k`.
   - Exact single-round BaseFold folding theorem `basefold_fold_step_exact`:
     folding `baseFoldEnc (m0, m1)` with multilinear challenge `r` recovers
     `baseFoldEnc ((1 - r) • m0 + r • m1)` identically!
   - Exact `k`-round recursive coupling `basefold_k_rounds_eq_mle`: `k` rounds of BaseFold code
     folding with challenges `(r_0, ..., r_{k-1})` terminate at `enc_0 (mle f r)`!
-/

namespace FRIBaseFold

open Polynomial
open scoped BigOperators

/-! ## Section 1: FRI Even-Odd Polynomial Decomposition & 2-to-1 Coset Folding -/

/-- Even part polynomial `P_even(Y) = ∑_{i ≤ deg/2} coeff(P, 2*i) * Y^i`. -/
noncomputable def friEven {F : Type*} [CommRing F] (P : Polynomial F) : Polynomial F :=
  ∑ i ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * i)) * X ^ i

/-- Odd part polynomial `P_odd(Y) = ∑_{i ≤ deg/2} coeff(P, 2*i + 1) * Y^i`. -/
noncomputable def friOdd {F : Type*} [CommRing F] (P : Polynomial F) : Polynomial F :=
  ∑ i ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * i + 1)) * X ^ i

/-- FRI 2-to-1 folded polynomial `friFold α P = P_even + C α * P_odd`. -/
noncomputable def friFold {F : Type*} [CommRing F] (α : F) (P : Polynomial F) : Polynomial F :=
  friEven P + C α * friOdd P

private lemma eval_sum_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (x : F) :
    (∑ i ∈ s, p i).eval x = ∑ i ∈ s, (p i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, eval_add, ih]

private lemma natDegree_sum_le_of_forall {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (d : ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ d) :
    (∑ i ∈ s, p i).natDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact le_trans (natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

/-- **FRI Exact Even-Odd Evaluation Decomposition**:
    for ANY polynomial `P` and ANY `x : F`, `P.eval x = (friEven P).eval (x^2) + x * (friOdd P).eval (x^2)`. -/
theorem fri_even_odd_decomp {F : Type*} [CommRing F] (P : Polynomial F) (x : F) :
    P.eval x = (friEven P).eval (x ^ 2) + x * (friOdd P).eval (x ^ 2) := by
  set m : ℕ := P.natDegree / 2 + 1
  have hlt : P.natDegree < 2 * m := by omega
  rw [eval_eq_sum_range' hlt]
  unfold friEven friOdd
  rw [eval_sum_local, eval_sum_local, Finset.mul_sum]
  have hpair : ∀ k : ℕ,
      (∑ j ∈ Finset.range (2 * k), P.coeff j * x ^ j) =
      (∑ i ∈ Finset.range k, P.coeff (2 * i) * (x ^ 2) ^ i) +
      (∑ i ∈ Finset.range k, x * (P.coeff (2 * i + 1) * (x ^ 2) ^ i)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ, Finset.sum_range_succ]
      have hp1 : x ^ (2 * k) = (x ^ 2) ^ k := by rw [pow_mul]
      have hp2 : x ^ (2 * k + 1) = x * (x ^ 2) ^ k := by rw [pow_succ', pow_mul]
      rw [hp1, hp2]
      ring
  rw [hpair m]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul, eval_C, eval_pow, eval_X]
  · apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul, eval_C, eval_pow, eval_X]

/-- **FRI 2-to-1 Coset Folding Verifier Identity**:
    for any field `F` (`2 ≠ 0`), any nonzero `x : F`, and any folding challenge `α : F`,
    `(friFold α P).eval (x^2) = (P.eval x + P.eval (-x)) / 2 + α * (P.eval x - P.eval (-x)) / (2 * x)`. -/
theorem fri_fold_coset_eval_exact {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (P : Polynomial F) (α x : F) (hx : x ≠ 0) :
    (friFold α P).eval (x ^ 2) =
      (P.eval x + P.eval (-x)) / 2 + α * (P.eval x - P.eval (-x)) / (2 * x) := by
  have hpos := fri_even_odd_decomp P x
  have hneg := fri_even_odd_decomp P (-x)
  have hsq : (-x) ^ 2 = x ^ 2 := by ring
  rw [hsq] at hneg
  unfold friFold
  rw [eval_add, eval_mul, eval_C, hpos, hneg]
  have h2x : 2 * x ≠ 0 := mul_ne_zero h2 hx
  field_simp [h2, h2x]
  ring

/-- **FRI Exact Degree Halving**:
    if `P.natDegree < 2 * d` (for `d ≥ 1`), then `(friFold α P).natDegree < d`! -/
theorem fri_fold_natDegree_lt {F : Type*} [CommRing F] (α : F) (P : Polynomial F)
    (d : ℕ) (hd : 1 ≤ d) (hP : P.natDegree < 2 * d) :
    (friFold α P).natDegree < d := by
  have hbound : P.natDegree / 2 ≤ d - 1 := by omega
  have heven : (friEven P).natDegree ≤ d - 1 := by
    unfold friEven
    apply natDegree_sum_le_of_forall
    intro i hi
    have hilt : i < P.natDegree / 2 + 1 := Finset.mem_range.mp hi
    exact le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_X_pow_le i) (by omega))
  have hodd : (friOdd P).natDegree ≤ d - 1 := by
    unfold friOdd
    apply natDegree_sum_le_of_forall
    intro i hi
    have hilt : i < P.natDegree / 2 + 1 := Finset.mem_range.mp hi
    exact le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_X_pow_le i) (by omega))
  have hfold : (friFold α P).natDegree ≤ d - 1 := by
    unfold friFold
    exact le_trans (natDegree_add_le _ _)
      (max_le heven (le_trans (natDegree_C_mul_le _ _) hodd))
  omega

/-- `k`-round iterated FRI folding with per-round challenges `α : ℕ → F`. -/
noncomputable def friFoldIter {F : Type*} [CommRing F] (α : ℕ → F) :
    ℕ → Polynomial F → Polynomial F
  | 0, P => P
  | k + 1, P => friFold (α k) (friFoldIter α k P)

/-- **`k`-Round FRI Recursive Degree-Halving Theorem**:
    starting from `P.natDegree < 2 ^ k`, `k` rounds of FRI folding always yield a constant
    polynomial (`(friFoldIter α k P).natDegree = 0`). -/
theorem fri_k_rounds_constant {F : Type*} [CommRing F] (α : ℕ → F) :
    ∀ (k : ℕ) (P : Polynomial F), P.natDegree < 2 ^ k →
      (friFoldIter α k P).natDegree = 0 := by
  intro k
  have hgen : ∀ (r m : ℕ) (P : Polynomial F), P.natDegree < 2 ^ (r + m) →
      (friFoldIter α r P).natDegree < 2 ^ m := by
    intro r
    induction r with
    | zero =>
      intro m P hP
      simpa [friFoldIter] using hP
    | succ r ih =>
      intro m P hP
      unfold friFoldIter
      have h1 : P.natDegree < 2 ^ (r + (m + 1)) := by
        have : r + (m + 1) = r + 1 + m := by omega
        rw [this]; exact hP
      have hprev := ih (m + 1) P h1
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      rw [hpow] at hprev
      exact fri_fold_natDegree_lt (α r) _ (2 ^ m) (Nat.one_le_two_pow) hprev
  intro P hP
  have h0 := hgen k 0 P (by simpa using hP)
  simp only [pow_zero] at h0
  omega

/-- **FRI Single-Coset Colinearity Soundness (`≤ 1 / |F|` in `ℚ`)**:
    if a cheating prover claims `(v_pos, v_neg)` at coset `{x, -x}` (`x ≠ 0, 2 ≠ 0`) that
    disagrees with `(P(x), P(-x))` in at least one point, then at most `1` folding challenge
    `α ∈ F` makes the claimed folded value `(v_pos + v_neg)/2 + α*(v_pos - v_neg)/(2*x)` match
    the true `(friFold α P).eval (x^2)`. -/
theorem fri_coset_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (P : Polynomial F) (x v_pos v_neg : F) (hx : x ≠ 0)
    (hcheat : v_pos ≠ P.eval x ∨ v_neg ≠ P.eval (-x)) :
    ((Finset.univ.filter (fun α : F =>
        (v_pos + v_neg) / 2 + α * (v_pos - v_neg) / (2 * x) =
          (friFold α P).eval (x ^ 2))).card : ℚ) /
      (Fintype.card F : ℚ) ≤ (1 : ℚ) / (Fintype.card F : ℚ) := by
  have h2x : 2 * x ≠ 0 := mul_ne_zero h2 hx
  set eEven : F := (v_pos + v_neg) / 2 - (P.eval x + P.eval (-x)) / 2
  set eOdd : F := (v_pos - v_neg) / (2 * x) - (P.eval x - P.eval (-x)) / (2 * x)
  have hne : eEven ≠ 0 ∨ eOdd ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨he0, ho0⟩
    have hsum : v_pos + v_neg = P.eval x + P.eval (-x) := by
      have : (v_pos + v_neg) / 2 = (P.eval x + P.eval (-x)) / 2 := sub_eq_zero.mp he0
      have := congrArg (fun z : F => 2 * z) this
      rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2] at this
      exact this
    have hdiff : v_pos - v_neg = P.eval x - P.eval (-x) := by
      have : (v_pos - v_neg) / (2 * x) = (P.eval x - P.eval (-x)) / (2 * x) := sub_eq_zero.mp ho0
      have := congrArg (fun z : F => (2 * x) * z) this
      rw [mul_div_cancel₀ _ h2x, mul_div_cancel₀ _ h2x] at this
      exact this
    have h2pos : 2 * (v_pos - P.eval x) = 0 := by linear_combination hsum + hdiff
    have h2neg : 2 * (v_neg - P.eval (-x)) = 0 := by linear_combination hsum - hdiff
    rcases hcheat with hp | hn
    · exact hp (sub_eq_zero.mp ((mul_eq_zero.mp h2pos).resolve_left h2))
    · exact hn (sub_eq_zero.mp ((mul_eq_zero.mp h2neg).resolve_left h2))
  have hfilt : Finset.univ.filter (fun α : F =>
        (v_pos + v_neg) / 2 + α * (v_pos - v_neg) / (2 * x) =
          (friFold α P).eval (x ^ 2)) =
      Finset.univ.filter (fun α : F => eEven + α * eOdd = 0) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fri_fold_coset_eval_exact h2 P α x hx]
    dsimp only [eEven, eOdd]
    constructor <;> intro h
    · field_simp [h2, h2x] at h ⊢
      linear_combination h
    · field_simp [h2, h2x] at h ⊢
      linear_combination h
  rw [hfilt]
  have hcard : (Finset.univ.filter (fun α : F => eEven + α * eOdd = 0)).card ≤ 1 := by
    by_cases ho : eOdd = 0
    · have he : eEven ≠ 0 := hne.resolve_right (not_not.mpr ho)
      have hempty : Finset.univ.filter (fun α : F => eEven + α * eOdd = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro α _
        simp [ho, he]
      rw [hempty]; simp
    · have hsub : Finset.univ.filter (fun α : F => eEven + α * eOdd = 0) ⊆ {-eEven / eOdd} := by
        intro α hα
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hα ⊢
        rw [eq_div_iff ho]
        linear_combination hα
      exact le_trans (Finset.card_le_card hsub) (by simp)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/-! ## Section 2: BaseFold (CRYPTO 2024) Foldable Linear Codes & Multilinear Equivalence -/

/-- Recursive BaseFold foldable-code encoder `G_k : ((Fin k → Bool) → F) → (Fin k → Bool) → F`
    built over a base linear code `enc0 : F → F` (`enc0 (a * x + b * y) = a * enc0 x + b * enc0 y`)
    and per-level nonzero diagonal twiddle tables `T : ∀ k, (Fin k → Bool) → F`:
    - `k = 0`: `enc0 (m fin0)`
    - `k + 1`: on `(false, j)` outputs `c_L(j) + T_k(j) * c_R(j)`,
               on `(true, j)` outputs `c_L(j) - T_k(j) * c_R(j)`! -/
def baseFoldEnc {F : Type*} [CommRing F] (enc0 : F → F)
    (T : ∀ k : ℕ, (Fin k → Bool) → F) :
    ∀ (k : ℕ), ((Fin k → Bool) → F) → (Fin k → Bool) → F
  | 0, m, _ => enc0 (m Fin.elim0)
  | k + 1, m, idx =>
    let cL := baseFoldEnc enc0 T k (fun b => m (Fin.cons false b)) (fun i => idx i.succ)
    let cR := baseFoldEnc enc0 T k (fun b => m (Fin.cons true b)) (fun i => idx i.succ)
    let tw := T k (fun i => idx i.succ)
    if idx 0 then cL - tw * cR else cL + tw * cR

/-- Linearity of `baseFoldEnc` whenever `enc0` is linear. -/
theorem baseFoldEnc_linear {F : Type*} [CommRing F] (enc0 : F → F)
    (hlin : ∀ a b x y : F, enc0 (a * x + b * y) = a * enc0 x + b * enc0 y)
    (T : ∀ k : ℕ, (Fin k → Bool) → F) :
    ∀ (k : ℕ) (a b : F) (m1 m2 : (Fin k → Bool) → F) (idx : Fin k → Bool),
      baseFoldEnc enc0 T k (fun x => a * m1 x + b * m2 x) idx =
        a * baseFoldEnc enc0 T k m1 idx + b * baseFoldEnc enc0 T k m2 idx := by
  intro k
  induction k with
  | zero =>
    intro a b m1 m2 idx
    unfold baseFoldEnc
    exact hlin a b _ _
  | succ k ih =>
    intro a b m1 m2 idx
    unfold baseFoldEnc
    dsimp only
    rw [ih a b (fun x => m1 (Fin.cons false x)) (fun x => m2 (Fin.cons false x)),
        ih a b (fun x => m1 (Fin.cons true x)) (fun x => m2 (Fin.cons true x))]
    split_ifs <;> ring

/-- Single BaseFold multilinear-FRI folding operator with challenge `r : F`:
    combines symmetric pair `(c(false, j), c(true, j))` into
    `(1 - r) * (c0 + c1)/2 + r * (c0 - c1)/(2 * T_k(j))`. -/
noncomputable def baseFoldStep {F : Type*} [Field F] {k : ℕ}
    (Tk : (Fin k → Bool) → F) (r : F) (c : (Fin (k + 1) → Bool) → F) (j : Fin k → Bool) : F :=
  let c0 := c (Fin.cons false j)
  let c1 := c (Fin.cons true j)
  (1 - r) * ((c0 + c1) / 2) + r * ((c0 - c1) / (2 * Tk j))

/-- **BaseFold (CRYPTO 2024) Exact Single-Round Folding Homomorphism**:
    folding `baseFoldEnc enc0 T (k + 1) m` with challenge `r` produces the EXACT `k`-level
    codeword `baseFoldEnc enc0 T k (fun b => (1 - r) * m(false, b) + r * m(true, b))`! -/
theorem basefold_fold_step_exact {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (enc0 : F → F) (hlin : ∀ a b x y : F, enc0 (a * x + b * y) = a * enc0 x + b * enc0 y)
    (T : ∀ k : ℕ, (Fin k → Bool) → F) (hT : ∀ (k : ℕ) (j : Fin k → Bool), T k j ≠ 0)
    (k : ℕ) (r : F) (m : (Fin (k + 1) → Bool) → F) (j : Fin k → Bool) :
    baseFoldStep (T k) r (baseFoldEnc enc0 T (k + 1) m) j =
      baseFoldEnc enc0 T k (fun b => (1 - r) * m (Fin.cons false b) + r * m (Fin.cons true b)) j := by
  rw [baseFoldEnc_linear enc0 hlin T k (1 - r) r]
  set cL : F := baseFoldEnc enc0 T k (fun b => m (Fin.cons false b)) j
  set cR : F := baseFoldEnc enc0 T k (fun b => m (Fin.cons true b)) j
  have h0 : baseFoldEnc enc0 T (k + 1) m (Fin.cons false j) = cL + T k j * cR := by
    simp [baseFoldEnc, cL, cR]
  have h1 : baseFoldEnc enc0 T (k + 1) m (Fin.cons true j) = cL - T k j * cR := by
    simp [baseFoldEnc, cL, cR]
  unfold baseFoldStep
  dsimp only
  rw [h0, h1]
  have hTk : T k j ≠ 0 := hT k j
  have h2T : 2 * T k j ≠ 0 := mul_ne_zero h2 hTk
  field_simp [h2, hTk, h2T]
  ring

/-- Multilinear evaluation folding `mleFold r f`: folds `k + 1`-var function along coordinate `0`
    at challenge `r`, matching `mle` recursive splitting. -/
def mleFoldIter {F : Type*} [CommRing F] :
    ∀ (k : ℕ), (Fin k → F) → ((Fin k → Bool) → F) → F
  | 0, _, f => f Fin.elim0
  | k + 1, r, f =>
    mleFoldIter k (fun i => r i.succ)
      (fun b => (1 - r 0) * f (Fin.cons false b) + r 0 * f (Fin.cons true b))

/-- `k`-round iterated BaseFold code folding down to a single base-code element. -/
noncomputable def baseFoldReduce {F : Type*} [Field F]
    (T : ∀ k : ℕ, (Fin k → Bool) → F) :
    ∀ (k : ℕ), (Fin k → F) → ((Fin k → Bool) → F) → F
  | 0, _, c => c Fin.elim0
  | k + 1, r, c =>
    baseFoldReduce T k (fun i => r i.succ) (baseFoldStep (T k) (r 0) c)

/-- **BaseFold (CRYPTO 2024) `k`-Round Multilinear-FRI Equivalence Theorem**:
    running `k` rounds of BaseFold code folding on `baseFoldEnc enc0 T k m` with verifier
    challenges `r : Fin k → F` terminates identically at `enc0 (mleFoldIter k r m)` — unifying
    FRI Reed-Solomon IOPP with multilinear polynomial evaluation for ANY foldable linear code! -/
theorem basefold_k_rounds_eq_mle {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (enc0 : F → F) (hlin : ∀ a b x y : F, enc0 (a * x + b * y) = a * enc0 x + b * enc0 y)
    (T : ∀ k : ℕ, (Fin k → Bool) → F) (hT : ∀ (k : ℕ) (j : Fin k → Bool), T k j ≠ 0) :
    ∀ (k : ℕ) (r : Fin k → F) (m : (Fin k → Bool) → F),
      baseFoldReduce T k r (baseFoldEnc enc0 T k m) = enc0 (mleFoldIter k r m) := by
  intro k
  induction k with
  | zero =>
    intro r m
    rfl
  | succ k ih =>
    intro r m
    unfold baseFoldReduce mleFoldIter
    have hstep : baseFoldStep (T k) (r 0) (baseFoldEnc enc0 T (k + 1) m) =
        baseFoldEnc enc0 T k
          (fun b => (1 - r 0) * m (Fin.cons false b) + r 0 * m (Fin.cons true b)) := by
      funext j
      exact basefold_fold_step_exact h2 enc0 hlin T hT k (r 0) m j
    rw [hstep]
    exact ih (fun i => r i.succ) _

end FRIBaseFold
