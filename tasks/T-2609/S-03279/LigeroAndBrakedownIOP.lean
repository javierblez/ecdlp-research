import Mathlib

/-!
# Ligero (CCS 2017) & Brakedown (CRYPTO 2023) Linear-Code Polynomial Commitments:
# Matrix Tensor Encoding, Linear/Hadamard Testing, and Exact Query Soundness

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Linear-Code Matrix Tensor Encoding & Commutation**:
   - General linear code predicate `IsLinearCode E` (`E(0) = 0`, `E(u + v) = E u + E v`,
     `E(a • u) = a • E u`), proved to commute with arbitrary finite linear combinations
     (`linear_code_sum_comm`).
   - **Ligero / Brakedown Row-Combination Completeness** (`ligero_row_combine_commutes_encode`):
     combining encoded rows `∑ i, r i * E(U i) c` identically equals `E(∑ i, r i • U i) c`.
   - **Tensor Bilinear Evaluation Completeness** (`ligero_tensor_eval_completeness`):
     `∑ j, (∑ i, qL i * U i j) * qR j = ∑ i, ∑ j, qL i * U i j * qR j`.
2. **Exact Minimum-Distance Column-Sampling Soundness (`≤ ((C - d_min) / C)^t` in `ℚ`)**:
   - Single-column query soundness `ligero_single_col_soundness_le`: if `v ≠ u` and `E` has
     minimum Hamming distance `d_min`, at most `C - d_min` columns out of `C` falsely accept.
   - **`t`-Query Independent Column Sampling Soundness** (`ligero_t_query_soundness_le`):
     for `t` independent uniform column queries `q : Fin t → Fin C`, the exact fraction of
     false-accepting tuples is bounded by `((C - d_min : ℚ) / C) ^ t`!
3. **Random Linear Row-Batching Soundness (`≤ 1 / |F|` in `ℚ`)**:
   - `ligero_row_batch_soundness_le`: if ANY row `i0` has a nonzero discrepancy `D i0 ≠ 0`,
     at most a `1 / |F|` fraction of random vectors `r : Fin M → F` satisfy `∑ i, r i * D i = 0`.
4. **Ligero Hadamard / Pointwise Multiplication Check**:
   - For Reed-Solomon / evaluation codes (`E_c(P) = P.eval (ω c)`), `E_c(P * Q - W) = E_c(P) * E_c(Q) - E_c(W)`
     (`ligero_rs_hadamard_column_identity`), certifying quadratic constraints in linear verifier time.
-/

namespace LigeroBrakedown

open Polynomial
open scoped BigOperators

/-! ## Section 1: Linear-Code Matrix Tensor Encoding & Completeness -/

/-- Linear code predicate for an encoder `E : (Fin N → F) → (Fin C → F)`. -/
structure IsLinearCode {F : Type*} [CommRing F] {N C : ℕ}
    (E : (Fin N → F) → (Fin C → F)) : Prop where
  map_zero : E (fun _ => 0) = fun _ => 0
  map_add : ∀ u v : Fin N → F, E (fun j => u j + v j) = fun c => E u c + E v c
  map_smul : ∀ (a : F) (u : Fin N → F), E (fun j => a * u j) = fun c => a * E u c

/-- Any linear code commutes with arbitrary finite sums of message vectors. -/
theorem linear_code_sum_comm {F ι : Type*} [CommRing F] [DecidableEq ι] {N C : ℕ}
    (E : (Fin N → F) → (Fin C → F)) (hE : IsLinearCode E)
    (s : Finset ι) (u : ι → Fin N → F) (c : Fin C) :
    E (fun j => ∑ i ∈ s, u i j) c = ∑ i ∈ s, E (u i) c := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun hE.map_zero c
  | insert a s has ih =>
    have hfun : (fun j => ∑ i ∈ insert a s, u i j) = fun j => u a j + ∑ i ∈ s, u i j := by
      funext j
      exact Finset.sum_insert has
    rw [hfun, congrFun (hE.map_add _ _) c, ih, Finset.sum_insert has]

/-- **Ligero / Brakedown Row-Combination Completeness**:
    for ANY `M × N` witness matrix `U`, linear code `E`, and challenge vector `r : Fin M → F`,
    encoding the linear row combination `∑ i, r i • U i` matches combining the encoded rows
    `∑ i, r i * E(U i)` at EVERY codeword column `c : Fin C`. -/
theorem ligero_row_combine_commutes_encode {F : Type*} [CommRing F] {M N C : ℕ}
    (E : (Fin N → F) → (Fin C → F)) (hE : IsLinearCode E)
    (U : Fin M → Fin N → F) (r : Fin M → F) (c : Fin C) :
    E (fun j => ∑ i : Fin M, r i * U i j) c = ∑ i : Fin M, r i * E (U i) c := by
  rw [linear_code_sum_comm E hE Finset.univ (fun i j => r i * U i j) c]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (hE.map_smul (r i) (U i)) c

/-- **Ligero / Brakedown Bilinear Tensor Evaluation Completeness**:
    combining witness rows with left tensor vector `qL` (`v j = ∑ i, qL i * U i j`) and
    taking inner product with right tensor vector `qR` equals `qL^T · U · qR`. -/
theorem ligero_tensor_eval_completeness {F : Type*} [CommRing F] {M N : ℕ}
    (U : Fin M → Fin N → F) (qL : Fin M → F) (qR : Fin N → F) :
    ∑ j : Fin N, (∑ i : Fin M, qL i * U i j) * qR j =
      ∑ i : Fin M, ∑ j : Fin N, qL i * U i j * qR j := by
  have h1 : ∀ j : Fin N, (∑ i : Fin M, qL i * U i j) * qR j =
      ∑ i : Fin M, qL i * U i j * qR j := by
    intro j
    rw [Finset.sum_mul]
  simp_rw [h1]
  exact Finset.sum_comm

/-! ## Section 2: Exact Minimum-Distance Column-Sampling Soundness (<= ((C - d)/C)^t) -/

/-- Hamming weight of a codeword `w : Fin C → F`. -/
def hammingWeight {F : Type*} [Zero F] [DecidableEq F] {C : ℕ} (w : Fin C → F) : ℕ :=
  (Finset.univ.filter (fun c : Fin C => w c ≠ 0)).card

/-- Minimum-distance property of a linear code `E`: every nonzero message encodes to a codeword
    of Hamming weight `≥ d_min`. -/
def HasMinDistance {F : Type*} [CommRing F] [DecidableEq F] {N C : ℕ}
    (E : (Fin N → F) → (Fin C → F)) (d_min : ℕ) : Prop :=
  ∀ u : Fin N → F, (∃ j : Fin N, u j ≠ 0) → d_min ≤ hammingWeight (E u)

/-- **Ligero / Brakedown Single-Column Sampling Soundness (`≤ (C - d_min) / C` in `ℚ`)**:
    if prover's claimed vector `v` disagrees with true `u` (`∃ j, v j ≠ u j`), and linear code
    `E` has minimum distance `d_min ≤ C`, then at most `C - d_min` columns `c : Fin C` satisfy
    `E v c = E u c`. -/
theorem ligero_single_col_soundness_le {F : Type*} [CommRing F] [DecidableEq F] {N C : ℕ}
    (E : (Fin N → F) → (Fin C → F)) (hE : IsLinearCode E) (d_min : ℕ)
    (hdist : HasMinDistance E d_min) (hdC : d_min ≤ C)
    (u v : Fin N → F) (hne : ∃ j : Fin N, v j ≠ u j) :
    (Finset.univ.filter (fun c : Fin C => E v c = E u c)).card ≤ C - d_min := by
  let diff : Fin N → F := fun j => v j - u j
  have hdiff_ne : ∃ j : Fin N, diff j ≠ 0 := by
    rcases hne with ⟨j, hj⟩
    exact ⟨j, sub_ne_zero.mpr hj⟩
  have hEdiff : ∀ c : Fin C, E diff c = E v c - E u c := by
    intro c
    have hneg : E (fun j => (-1 : F) * u j) c = -E u c := by
      rw [congrFun (hE.map_smul (-1) u) c]; ring
    have hfun : diff = fun j => v j + (-1 : F) * u j := by
      funext j; dsimp only [diff]; ring
    rw [hfun, congrFun (hE.map_add _ _) c, hneg]
    ring
  have hwt : d_min ≤ (Finset.univ.filter (fun c : Fin C => E v c ≠ E u c)).card := by
    have h1 := hdist diff hdiff_ne
    unfold hammingWeight at h1
    have hfilt : Finset.univ.filter (fun c : Fin C => E diff c ≠ 0) =
        Finset.univ.filter (fun c : Fin C => E v c ≠ E u c) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hEdiff, sub_ne_zero]
    rw [← hfilt]
    exact h1
  have hpart : (Finset.univ.filter (fun c : Fin C => E v c = E u c)).card +
      (Finset.univ.filter (fun c : Fin C => E v c ≠ E u c)).card = C := by
    rw [← Finset.card_union_of_disjoint]
    · have hunion : Finset.univ.filter (fun c : Fin C => E v c = E u c) ∪
          Finset.univ.filter (fun c : Fin C => E v c ≠ E u c) = Finset.univ := by
        ext c
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact eq_or_ne (E v c) (E u c)
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
      exact hc2 hc1
  omega

/-- **`t`-Query Independent Column-Sampling Soundness (`≤ ((C - d_min) / C)^t` in `ℚ`)**:
    sampling `t` independent uniform column indices `q : Fin t → Fin C` reduces false-acceptance
    probability for any inconsistent vector `v ≠ u` exponentially to `((C - d_min) / C)^t`! -/
theorem ligero_t_query_soundness_le {F : Type*} [CommRing F] [DecidableEq F] {N C t : ℕ}
    (hC : 0 < C) (E : (Fin N → F) → (Fin C → F)) (hE : IsLinearCode E) (d_min : ℕ)
    (hdist : HasMinDistance E d_min) (hdC : d_min ≤ C)
    (u v : Fin N → F) (hne : ∃ j : Fin N, v j ≠ u j) :
    ((Finset.univ.filter (fun q : Fin t → Fin C => ∀ k : Fin t, E v (q k) = E u (q k))).card : ℚ) /
      ((C : ℚ) ^ t) ≤ (((C - d_min : ℕ) : ℚ) / (C : ℚ)) ^ t := by
  let badCols : Finset (Fin C) := Finset.univ.filter (fun c : Fin C => E v c = E u c)
  have hbad_le : badCols.card ≤ C - d_min :=
    ligero_single_col_soundness_le E hE d_min hdist hdC u v hne
  have hcard_eq :
      (Finset.univ.filter (fun q : Fin t → Fin C => ∀ k : Fin t, E v (q k) = E u (q k))).card =
      badCols.card ^ t := by
    have hfilt : Finset.univ.filter (fun q : Fin t → Fin C => ∀ k : Fin t, E v (q k) = E u (q k)) =
        Fintype.piFinset (fun _ : Fin t => badCols) := by
      ext q
      simp [badCols, Fintype.mem_piFinset]
    rw [hfilt, Fintype.card_piFinset]
    simp
  rw [hcard_eq, div_pow]
  have hCpos : (0 : ℚ) ≤ (C : ℚ) ^ t := le_of_lt (pow_pos (Nat.cast_pos.mpr hC) t)
  refine div_le_div_of_nonneg_right ?_ hCpos
  have hpow : (badCols.card ^ t : ℕ) ≤ (C - d_min) ^ t := Nat.pow_le_pow_left hbad_le t
  exact_mod_cast hpow

/-! ## Section 3: Random Linear Row-Batching Soundness (<= 1 / |F| in Q) -/

/-- **Ligero / Brakedown Random Row-Batching Exact Soundness (`≤ 1 / |F|` in `ℚ`)**:
    if ANY row `i0` has a nonzero discrepancy `D i0 ≠ 0`, then over uniform random
    `r : Fin M → F`, at most `|F|^(M - 1)` vectors (fraction `1 / |F|`) satisfy
    `∑ i : Fin M, r i * D i = 0`. -/
theorem ligero_row_batch_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {M : ℕ}
    (D : Fin M → F) (i0 : Fin M) (hbad : D i0 ≠ 0) :
    ((Finset.univ.filter (fun r : Fin M → F => ∑ i : Fin M, r i * D i = 0)).card : ℚ) /
      ((Fintype.card F : ℚ) ^ M) ≤ (1 : ℚ) / (Fintype.card F : ℚ) := by
  have hFpos : (0 : ℚ) < (Fintype.card F : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_mul :
      (Finset.univ.filter (fun r : Fin M → F => ∑ i : Fin M, r i * D i = 0)).card * Fintype.card F ≤
      Fintype.card F ^ M := by
    -- Inject `badSet × F` into `Fin M → F` via `(r, t) ↦ Function.update r i0 t`!
    -- For fixed other coords `r_other`, `r i0` is UNIQUELY determined by `-(∑_{i ≠ i0} r i * D i) / D i0`!
    let f : ((Fin M → F) × F) → (Fin M → F) := fun p => Function.update p.1 i0 p.2
    let S := (Finset.univ.filter (fun r : Fin M → F => ∑ i : Fin M, r i * D i = 0)) ×ˢ (Finset.univ : Finset F)
    have hinj : Set.InjOn f S := by
      intro p1 hp1 p2 hp2 heq
      simp only [S, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true] at hp1 hp2
      have h2 : p1.2 = p2.2 := by
        have := congrFun heq i0
        simpa [f] using this
      have hother : ∀ i : Fin M, i ≠ i0 → p1.1 i = p2.1 i := by
        intro i hi
        have := congrFun heq i
        simpa [f, hi] using this
      have hsum_erase : ∑ i ∈ Finset.univ.erase i0, p1.1 i * D i =
          ∑ i ∈ Finset.univ.erase i0, p2.1 i * D i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hother i (Finset.mem_erase.mp hi).1]
      have hp1' := hp1
      have hp2' := hp2
      rw [← Finset.add_sum_erase Finset.univ (fun i => p1.1 i * D i) (Finset.mem_univ i0)] at hp1'
      rw [← Finset.add_sum_erase Finset.univ (fun i => p2.1 i * D i) (Finset.mem_univ i0)] at hp2'
      have hi0_eq : p1.1 i0 = p2.1 i0 := by
        have hmul : (p1.1 i0 - p2.1 i0) * D i0 = 0 := by
          linear_combination hp1' - hp2' - hsum_erase
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hbad)
      apply Prod.ext
      · funext i
        by_cases hi : i = i0
        · rw [hi, hi0_eq]
        · exact hother i hi
      · exact h2
    have hle : S.card ≤ (Finset.univ : Finset (Fin M → F)).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_univ _
    simpa [S, Finset.card_product, Fintype.card_fun, Fintype.card_fin] using hle
  rw [div_le_div_iff₀ (pow_pos hFpos M) hFpos]
  have hq : ((Finset.univ.filter (fun r : Fin M → F => ∑ i : Fin M, r i * D i = 0)).card : ℚ) *
        (Fintype.card F : ℚ) ≤ 1 * (Fintype.card F : ℚ) ^ M := by
    rw [one_mul]
    exact_mod_cast hcard_mul
  exact hq

/-! ## Section 4: Ligero Hadamard / Pointwise Multiplication Check Over RS Codes -/

/-- **Ligero Reed-Solomon Quadratic (Hadamard) Column Consistency Identity**:
    for evaluation codewords `P.eval (ω c)`, `Q.eval (ω c)`, `W.eval (ω c)`, checking
    `P_i(ω c) * Q_i(ω c) - W_i(ω c)` across rows `i` linearly batched by `r : Fin M → F`
    equals `(∑ i, C(r i) * (P_i * Q_i - W_i)).eval (ω c)` at every column `c : Fin C`. -/
theorem ligero_rs_hadamard_column_identity {F : Type*} [CommRing F] {M C : ℕ}
    (ω : Fin C → F) (P Q W : Fin M → Polynomial F) (r : Fin M → F) (c : Fin C) :
    (∑ i : Fin M, Polynomial.C (r i) * (P i * Q i - W i)).eval (ω c) =
      ∑ i : Fin M, r i * ((P i).eval (ω c) * (Q i).eval (ω c) - (W i).eval (ω c)) := by
  have heval_sum : ∀ (s : Finset (Fin M)) (p : Fin M → Polynomial F) (x : F),
      (∑ i ∈ s, p i).eval x = ∑ i ∈ s, (p i).eval x := by
    intro s p x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, eval_add, ih]
  rw [heval_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [eval_mul, eval_C, eval_sub]

end LigeroBrakedown
