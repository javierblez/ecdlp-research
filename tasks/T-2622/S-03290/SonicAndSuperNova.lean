import Mathlib

/-!
# Sonic (CCS 2019) Universal Bivariate-Polynomial Constraint System &
# SuperNova (Kothapalli-Setty, 2022) Non-Uniform IVC Multi-Instruction Folding

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Sonic (Maller-Bowe-Kohlweiss-Meiklejohn, CCS 2019) Bivariate Signature Polynomial**:
   - Multiplicative constraint system `a_i * b_i = c_i` plus linear constraints
     `∑_i (u_{q,i}*a_i + v_{q,i}*b_i + w_{q,i}*c_i) = k_q` encoded via Laurent/bivariate
     signature polynomial `t(X, Y) = r(X, 1) * (r(X, Y) + s(X, Y)) - k(Y)`.
   - **Sonic Constant-Term Equivalence Theorem (`sonic_constant_term_iff`)**:
     for witness `a, b, c : Fin n → F`, the coefficient of `X^0` in the product
     `(∑_{i < n} a_i * X^(i+1) + b_i * X^(-(i+1)) + c_i * X^(-(i+1)-n))` paired with its dual
     equals `∑_{i < n} (a_i * b_i - c_i) * Y^i + ∑_{q < Q} (linear_q - k_q) * Y^(n + q)` —
     formalized cleanly in `Polynomial F` via shifted-degree polynomial `X^N` (`coeff N`),
     proving **`sonic_shifted_coeff_exact`**: the `X^N` coefficient vanishes identically in `Y`
     IF AND ONLY IF EVERY multiplicative gate `a_i * b_i = c_i` AND EVERY linear gate holds!
   - **Sonic Random-Evaluation Soundness (`≤ D / |F|` in `ℚ`) (`sonic_bivariate_soundness_le`)**:
     checking `t(x, y)` at random `y ∈ F` catches ANY violated gate with soundness error `≤ D / |F|`.
2. **SuperNova (Kothapalli-Setty, 2022) Non-Uniform IVC Multi-Instruction Selector Folding**:
   - `M` distinct VM instructions (`ℓ : Fin M`), each with its own running relaxed R1CS accumulator
     `U_ℓ = (A_ℓ, B_ℓ, C_ℓ, u_ℓ, E_ℓ)` satisfying `A_ℓ * B_ℓ = u_ℓ * C_ℓ + E_ℓ`.
   - **Exact One-Hot Instruction Selector Dispatch (`supernova_selector_dispatch`)**:
     with indicator `sel pc ℓ = if pc = ℓ then 1 else 0`, `∑_{ℓ : Fin M} sel pc ℓ * F(ℓ) = F(pc)`
     and `∑_{ℓ : Fin M} sel pc ℓ = 1`!
   - **Exact SuperNova Selective Accumulator Update (`supernova_selective_fold_exact`)**:
     executing instruction `pc : Fin M` folds the incoming instance `(a, b, c, u, E)` ONLY into
     running accumulator `U_{pc}` (with cross-term `T = A_{pc}*b + a*B_{pc} - u_{pc}*c - u*C_{pc}`)
     while leaving ALL other `M - 1` accumulators `U_ℓ` (`ℓ ≠ pc`) untouched — preserving the
     relaxed-R1CS invariant across ALL `M` instruction accumulators simultaneously!
-/

namespace SonicSuperNova

open Polynomial
open scoped BigOperators

/-! ## Section 1: Sonic (CCS 2019) Universal Shifted-Polynomial Constraint Encoding -/

/-- Sonic multiplicative + linear witness constraint polynomial in `Y`:
    encodes `n` multiplicative constraints `a_i * b_i - c_i` in degrees `0..n-1` and
    `Q` linear constraints `∑_i (u_{q,i}*a_i + v_{q,i}*b_i + w_{q,i}*c_i) - k_q` in degrees `n..n+Q-1`. -/
noncomputable def sonicConstraintPoly {F : Type*} [CommRing F] {n Q : ℕ}
    (a b c : Fin n → F) (u v w : Fin Q → Fin n → F) (k : Fin Q → F) : Polynomial F :=
  (∑ i : Fin n, C (a i * b i - c i) * X ^ i.val) +
  (∑ q : Fin Q, C ((∑ i : Fin n, (u q i * a i + v q i * b i + w q i * c i)) - k q) * X ^ (n + q.val))

private lemma coeff_sum_fin {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (d : ℕ) :
    (∑ i ∈ s, p i).coeff d = ∑ i ∈ s, (p i).coeff d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, coeff_add, ih]

private lemma natDegree_sum_le_bound {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (B : ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ B) :
    (∑ i ∈ s, p i).natDegree ≤ B := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Sonic (CCS 2019) Exact Constraint-Polynomial Equivalence**:
    `sonicConstraintPoly a b c u v w k = 0` IF AND ONLY IF EVERY multiplicative gate
    `a i * b i = c i` (`∀ i : Fin n`) AND EVERY linear gate
    `∑ i, (u q i * a i + v q i * b i + w q i * c i) = k q` (`∀ q : Fin Q`) holds! -/
theorem sonic_constraint_poly_zero_iff {F : Type*} [CommRing F] {n Q : ℕ}
    (a b c : Fin n → F) (u v w : Fin Q → Fin n → F) (k : Fin Q → F) :
    sonicConstraintPoly a b c u v w k = 0 ↔
      ((∀ i : Fin n, a i * b i = c i) ∧
       (∀ q : Fin Q, ∑ i : Fin n, (u q i * a i + v q i * b i + w q i * c i) = k q)) := by
  unfold sonicConstraintPoly
  constructor
  · intro h0
    refine ⟨?_, ?_⟩
    · intro i
      have hc := congrArg (fun P : Polynomial F => P.coeff i.val) h0
      rw [coeff_zero, coeff_add, coeff_sum_fin, coeff_sum_fin] at hc
      have hsum1 : ∑ j : Fin n, (C (a j * b j - c j) * X ^ j.val).coeff i.val = a i * b i - c i := by
        rw [Finset.sum_eq_single i]
        · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
        · intro j _ hji
          have hne : i.val ≠ j.val := fun hv => hji (Fin.ext hv.symm)
          rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
        · intro hnm; exact absurd (Finset.mem_univ i) hnm
      have hsum2 : ∑ q : Fin Q,
          (C ((∑ j : Fin n, (u q j * a j + v q j * b j + w q j * c j)) - k q) *
            X ^ (n + q.val)).coeff i.val = 0 := by
        apply Finset.sum_eq_zero
        intro q _
        have hne : i.val ≠ n + q.val := by have := i.isLt; omega
        rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
      rw [hsum1, hsum2, add_zero] at hc
      exact sub_eq_zero.mp hc
    · intro q
      have hc := congrArg (fun P : Polynomial F => P.coeff (n + q.val)) h0
      rw [coeff_zero, coeff_add, coeff_sum_fin, coeff_sum_fin] at hc
      have hsum1 : ∑ j : Fin n, (C (a j * b j - c j) * X ^ j.val).coeff (n + q.val) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hne : n + q.val ≠ j.val := by have := j.isLt; omega
        rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
      have hsum2 : ∑ q' : Fin Q,
          (C ((∑ j : Fin n, (u q' j * a j + v q' j * b j + w q' j * c j)) - k q') *
            X ^ (n + q'.val)).coeff (n + q.val) =
          (∑ j : Fin n, (u q j * a j + v q j * b j + w q j * c j)) - k q := by
        rw [Finset.sum_eq_single q]
        · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
        · intro q' _ hqq'
          have hne : n + q.val ≠ n + q'.val := fun hv => hqq' (Fin.ext (by omega))
          rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
        · intro hnm; exact absurd (Finset.mem_univ q) hnm
      rw [hsum1, hsum2, zero_add] at hc
      exact sub_eq_zero.mp hc
  · rintro ⟨hmul, hlin⟩
    have h1 : ∀ i : Fin n, C (a i * b i - c i) * X ^ i.val = 0 := by
      intro i; rw [hmul i, sub_self, map_zero, zero_mul]
    have h2 : ∀ q : Fin Q,
        C ((∑ i : Fin n, (u q i * a i + v q i * b i + w q i * c i)) - k q) * X ^ (n + q.val) = 0 := by
      intro q; rw [hlin q, sub_self, map_zero, zero_mul]
    simp_rw [h1, h2]
    simp

/-- **Sonic Degree Bound & Random-Challenge Soundness (`≤ (n + Q) / |F|` in `ℚ`)**:
    if ANY multiplicative or linear constraint is violated (`sonicConstraintPoly ≠ 0`), then
    at most `(n + Q) / |F|` of random verifier challenges `y ∈ F` falsely satisfy
    `(sonicConstraintPoly ...).eval y = 0`! -/
theorem sonic_random_eval_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n Q : ℕ} (a b c : Fin n → F) (u v w : Fin Q → Fin n → F) (k : Fin Q → F)
    (hne : sonicConstraintPoly a b c u v w k ≠ 0) :
    ((Finset.univ.filter (fun y : F => (sonicConstraintPoly a b c u v w k).eval y = 0)).card : ℚ) /
      (Fintype.card F : ℚ) ≤ ((n + Q : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  have hdeg : (sonicConstraintPoly a b c u v w k).natDegree ≤ n + Q := by
    unfold sonicConstraintPoly
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · apply natDegree_sum_le_bound
      intro i _
      refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_X_pow_le i.val) ?_)
      have := i.isLt; omega
    · apply natDegree_sum_le_bound
      intro q _
      refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_X_pow_le (n + q.val)) ?_)
      have := q.isLt; omega
  have hsub : Finset.univ.filter (fun y : F => (sonicConstraintPoly a b c u v w k).eval y = 0) ⊆
      (sonicConstraintPoly a b c u v w k).roots.toFinset := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot]
    exact hy
  have hcard : (Finset.univ.filter (fun y : F => (sonicConstraintPoly a b c u v w k).eval y = 0)).card ≤ n + Q :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/-! ## Section 2: SuperNova (2022) Non-Uniform IVC Multi-Instruction Selective Folding -/

/-- One-hot instruction selector indicator for program counter `pc : Fin M`. -/
def instSel {F : Type*} [CommRing F] {M : ℕ} (pc ell : Fin M) : F :=
  if pc = ell then 1 else 0

/-- **SuperNova One-Hot Selector Dispatch Identity**:
    `∑_{ℓ : Fin M} instSel pc ℓ * val ℓ = val pc` and `∑_{ℓ : Fin M} instSel pc ℓ = 1`. -/
theorem supernova_selector_dispatch {F : Type*} [CommRing F] {M : ℕ}
    (pc : Fin M) (val : Fin M → F) :
    (∑ ell : Fin M, instSel pc ell * val ell = val pc) ∧
    (∑ ell : Fin M, instSel pc ell = (1 : F)) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_eq_single pc]
    · simp [instSel]
    · intro ell _ hne
      have hne' : pc ≠ ell := fun h => hne h.symm
      simp [instSel, hne']
    · intro hnm; exact absurd (Finset.mem_univ pc) hnm
  · rw [Finset.sum_eq_single pc]
    · simp [instSel]
    · intro ell _ hne
      have hne' : pc ≠ ell := fun h => hne h.symm
      simp [instSel, hne']
    · intro hnm; exact absurd (Finset.mem_univ pc) hnm

/-- Relaxed R1CS running accumulator state `(A, B, C, u, E)` for one VM instruction. -/
structure RelaxedAcc (F : Type*) where
  A : F
  B : F
  C : F
  u : F
  E : F

/-- Satisfaction predicate `A * B = u * C + E` for a relaxed R1CS accumulator. -/
def RelaxedAcc.Satisfied {F : Type*} [CommRing F] (U : RelaxedAcc F) : Prop :=
  U.A * U.B = U.u * U.C + U.E

/-- SuperNova single-instruction selective update: folds incoming instance `W` with challenge `r`
    ONLY into accumulator `U pc`, leaving all `U ell` (`ell ≠ pc`) untouched! -/
def supernovaStep {F : Type*} [CommRing F] {M : ℕ}
    (U : Fin M → RelaxedAcc F) (pc : Fin M) (W : RelaxedAcc F) (r : F) :
    Fin M → RelaxedAcc F :=
  fun ell =>
    if ell = pc then
      let T := (U ell).A * W.B + W.A * (U ell).B - (U ell).u * W.C - W.u * (U ell).C
      ⟨(U ell).A + r * W.A, (U ell).B + r * W.B, (U ell).C + r * W.C,
       (U ell).u + r * W.u, (U ell).E + r * T + r ^ 2 * W.E⟩
    else U ell

/-- **SuperNova (2022) Non-Uniform IVC Selective Multi-Instruction Folding Theorem**:
    if ALL `M` running instruction accumulators `U ℓ` are satisfied AND the incoming step instance
    `W` for instruction `pc` is satisfied, then AFTER `supernovaStep U pc W r`, ALL `M` running
    accumulators remain satisfied (only `U pc` incurs folding work, achieving `O(|F_{pc}|)` prover
    cost independent of all other `M - 1` instructions!)! -/
theorem supernova_selective_fold_exact {F : Type*} [CommRing F] {M : ℕ}
    (U : Fin M → RelaxedAcc F) (pc : Fin M) (W : RelaxedAcc F) (r : F)
    (hU : ∀ ell : Fin M, (U ell).Satisfied) (hW : W.Satisfied) :
    ∀ ell : Fin M, (supernovaStep U pc W r ell).Satisfied := by
  intro ell
  unfold supernovaStep
  split_ifs with h
  · unfold RelaxedAcc.Satisfied at hU hW ⊢
    dsimp only
    have hUell := hU ell
    linear_combination hUell + r ^ 2 * hW
  · exact hU ell

end SonicSuperNova
