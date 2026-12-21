import Mathlib

/-!
# Kuszmaul (2019) Verkle Trees & Caulk (CCS 2022) Sublinear Pairing-Based Lookup Arguments

Standalone Lean 4 + Mathlib formalization of KZG-based Verkle tree multi-openings and
Caulk sublinear lookup arguments over finite fields `F`:

1. **Kuszmaul (2019) / Feist-Khovratovich Verkle Tree Vector Commitments & Multi-Openings**:
   - Polynomial single-point opening characterization: `f.eval z = y ↔ (X - C z) ∣ (f - C y)`.
   - Exact Verkle Lagrange interpolation polynomial `verklePoly` over any distinct domain `dom : Fin m → F`:
     `eval (dom j) (verklePoly dom v) = v j` (exact Kronecker delta on `dom`).
   - **Feist-Khovratovich Random-Linear-Combination Multi-Opening Completeness**:
     batching `k` valid node openings `f_j - C y_j = q_j * (X - C z_j)` with powers `r^j` gives
     exact rational aggregation `g(t) = ∑ j, r^j * (f_j(t) - y_j) / (t - z_j)` for every `t ∉ {z_j}`.
   - **Exact RLC Batch Soundness (`≤ (k - 1) / |F|` in `ℚ`)**:
     for ANY nonzero error vector `E : Fin k → F` (`∃ j0, E j0 ≠ 0`), at most `k - 1` challenges
     `r ∈ F` satisfy `∑ j, r^j * E j = 0`, bounding false batch acceptance by `(k - 1) / |F|`!
   - **Verkle `d`-Level Path Binding Bound**: telescoping union bound across `d` tree levels.
2. **Caulk (CCS 2022) Sublinear Pairing-Based Lookup Arguments**:
   - Table vanishing polynomial `tableVanish N = X^N - 1` and subtable vanishing polynomial
     `subtableVanish I = ∏ a ∈ I, (X - C a)`.
   - **Caulk Subtable Divisibility Characterization (`caulk_subtable_divisibility`)**:
     `subtableVanish I ∣ tableVanish N ↔ ∀ a ∈ I, a ^ N = 1` (exact `I ⊆ H` membership!).
   - **Caulk Sublinear Table-Subpolynomial Relation (`caulk_table_subtable_relation`)**:
     if `∀ a ∈ I, C.eval a = T.eval a`, then `subtableVanish I ∣ (T - C)` (enabling `O(|I|^2)`
     proving time independent of total table size `N`!).
   - **Caulk Blinded Vanishing & Zero-Knowledge Preservation (`caulk_blinding_preserves_relations`)**:
     blinding `Z_I' = C r1 * subtableVanish I` (`r1 ≠ 0`) and `C' = C + C r2 * subtableVanish I`
     preserves BOTH `Z_I' ∣ tableVanish N`, `Z_I' ∣ (T - C')`, AND every evaluation on `I`!
   - **Caulk Recursive-Squaring Unity-of-Roots Proof (`caulk_unity_squaring_chain`)**:
     proving `a^(2^n) = 1` in `n = log_2 N` quadratic constraints `u_0 = a`, `u_{i+1} = u_i^2`, `u_n = 1`
     is identically equivalent to `a^(2^n) = 1` with `u_i = a^(2^i)` for all `i ≤ n`!

Zero `sorry`, zero custom axioms, strictly core axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace VerkleAndCaulk

open Polynomial

/-! ## Section 1: Kuszmaul (2019) / Feist-Khovratovich Verkle Tree Vector Commitments & Multi-Openings -/

private theorem eval_sum_local {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → Polynomial F) (x : F) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, eval_add, ih, Finset.sum_insert has]

private theorem eval_prod_local {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → Polynomial F) (x : F) :
    (∏ i ∈ s, g i).eval x = ∏ i ∈ s, (g i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, eval_mul, ih, Finset.prod_insert has]

private theorem coeff_sum_local {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → Polynomial F) (n : ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, coeff_add, ih, Finset.sum_insert has]

private theorem natDegree_sum_le_of_forall {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → Polynomial F) (d : ℕ) (h : ∀ i ∈ s, (g i).natDegree ≤ d) :
    (∑ i ∈ s, g i).natDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact le_trans (natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

/-- **KZG / Verkle Single-Point Opening Characterization**:
    `f.eval z = y ↔ (X - C z) ∣ (f - C y)` over any commutative ring `F`. -/
theorem verkle_single_opening_iff {F : Type*} [CommRing F] (f : Polynomial F) (z y : F) :
    f.eval z = y ↔ (X - C z) ∣ (f - C y) := by
  rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_eq_zero]

/-- Lagrange basis polynomial `L_i(X) = ∏_{j ≠ i} (X - dom j) / (dom i - dom j)` for distinct
    Verkle node domain points `dom : Fin m → F`. -/
noncomputable def verkleLagrange {F : Type*} [Field F] {m : ℕ}
    (dom : Fin m → F) (i : Fin m) : Polynomial F :=
  ∏ j ∈ Finset.univ.erase i, C ((dom i - dom j)⁻¹) * (X - C (dom j))

/-- Verkle internal-node commitment polynomial `verklePoly dom v = ∑ i, C (v i) * L_i(X)`. -/
noncomputable def verklePoly {F : Type*} [Field F] {m : ℕ}
    (dom : Fin m → F) (v : Fin m → F) : Polynomial F :=
  ∑ i : Fin m, C (v i) * verkleLagrange dom i

/-- Exact Kronecker delta of Verkle Lagrange basis on distinct domain points `dom`. -/
theorem verkleLagrange_eval {F : Type*} [Field F] {m : ℕ}
    (dom : Fin m → F) (hinj : Function.Injective dom) (i k : Fin m) :
    (verkleLagrange dom i).eval (dom k) = if i = k then 1 else 0 := by
  unfold verkleLagrange
  rw [eval_prod_local]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    apply Finset.prod_eq_one
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hne : dom i - dom j ≠ 0 := sub_ne_zero.mpr (fun h => hji (hinj h).symm)
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    exact inv_mul_cancel₀ hne
  · simp only [hik, ↓reduceIte]
    have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
    apply Finset.prod_eq_zero hk_mem
    simp

/-- **Verkle Node Polynomial Exact Interpolation**:
    `(verklePoly dom v).eval (dom k) = v k` for every child slot `k : Fin m`. -/
theorem verklePoly_eval {F : Type*} [Field F] {m : ℕ}
    (dom : Fin m → F) (hinj : Function.Injective dom) (v : Fin m → F) (k : Fin m) :
    (verklePoly dom v).eval (dom k) = v k := by
  unfold verklePoly
  rw [eval_sum_local]
  have hterm : ∀ i : Fin m, (C (v i) * verkleLagrange dom i).eval (dom k) =
      if i = k then v k else 0 := by
    intro i
    rw [eval_mul, eval_C, verkleLagrange_eval dom hinj i k]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ k]
  simp

/-- **Feist-Khovratovich Verkle Multi-Opening Completeness**:
    given `k` valid node openings `f_j - C y_j = q_j * (X - C z_j)`, the RLC quotient polynomial
    `g(X) = ∑ j, C (r^j) * q_j(X)` evaluates at ANY challenge `t ∉ {z_j}` to the exact rational
    combination `∑ j, r^j * (f_j(t) - y_j) / (t - z_j)`! -/
theorem verkle_multi_opening_completeness {F : Type*} [Field F] {k : ℕ}
    (f q : Fin k → Polynomial F) (z y : Fin k → F)
    (hopen : ∀ j : Fin k, f j - C (y j) = q j * (X - C (z j)))
    (r t : F) (ht : ∀ j : Fin k, t - z j ≠ 0) :
    (∑ j : Fin k, C (r ^ j.val) * q j).eval t =
      ∑ j : Fin k, r ^ j.val * ((f j).eval t - y j) / (t - z j) := by
  rw [eval_sum_local]
  apply Finset.sum_congr rfl
  intro j _
  have hval := congrArg (fun p : Polynomial F => p.eval t) (hopen j)
  simp only [eval_sub, eval_C, eval_mul, eval_X] at hval
  have hq : (q j).eval t = ((f j).eval t - y j) / (t - z j) :=
    eq_div_of_mul_eq (ht j) hval.symm
  rw [eval_mul, eval_C, hq, mul_div_assoc]

/-- Error polynomial `∑ j : Fin k, C (E j) * X ^ j.val` for RLC batching soundness. -/
noncomputable def rlcErrorPoly {F : Type*} [Field F] {k : ℕ} (E : Fin k → F) : Polynomial F :=
  ∑ j : Fin k, C (E j) * X ^ j.val

private theorem rlcErrorPoly_coeff {F : Type*} [Field F] {k : ℕ} (E : Fin k → F) (j : Fin k) :
    (rlcErrorPoly E).coeff j.val = E j := by
  unfold rlcErrorPoly
  rw [coeff_sum_local]
  rw [Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro i _ hij
    have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    simp [coeff_C_mul, coeff_X_pow, hne]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem rlcErrorPoly_natDegree_le {F : Type*} [Field F] {k : ℕ} (E : Fin k → F) :
    (rlcErrorPoly E).natDegree ≤ k - 1 := by
  unfold rlcErrorPoly
  apply natDegree_sum_le_of_forall
  intro j _
  refine le_trans (natDegree_C_mul_le _ _) ?_
  refine le_trans (natDegree_X_pow_le j.val) ?_
  omega

/-- **Verkle RLC Multi-Opening Exact Soundness (`≤ (k - 1) / |F|` in `ℚ`)**:
    if ANY of the `k` openings has a nonzero error `E j0 ≠ 0`, then at most `k - 1` challenges
    `r ∈ F` make `∑ j, r^j * E j = 0`, bounding false acceptance probability by `(k - 1) / |F|`. -/
theorem verkle_rlc_soundness_prob_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (E : Fin k → F) (j0 : Fin k) (hbad : E j0 ≠ 0) :
    ((Finset.univ.filter (fun r : F => ∑ j : Fin k, r ^ j.val * E j = 0)).card : ℚ) /
      (Fintype.card F : ℚ) ≤ ((k - 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  have hpne : rlcErrorPoly E ≠ 0 := by
    intro h0
    have hc := rlcErrorPoly_coeff E j0
    rw [h0, coeff_zero] at hc
    exact hbad hc.symm
  have hdeg : (rlcErrorPoly E).natDegree ≤ k - 1 := rlcErrorPoly_natDegree_le E
  have heval : ∀ r : F, (rlcErrorPoly E).eval r = ∑ j : Fin k, r ^ j.val * E j := by
    intro r
    unfold rlcErrorPoly
    rw [eval_sum_local]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  have hsub : Finset.univ.filter (fun r : F => ∑ j : Fin k, r ^ j.val * E j = 0) ⊆
      (rlcErrorPoly E).roots.toFinset := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Multiset.mem_toFinset, mem_roots hpne, IsRoot, heval]
    exact hr
  have hcard : (Finset.univ.filter (fun r : F => ∑ j : Fin k, r ^ j.val * E j = 0)).card ≤ k - 1 :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

/-- **Verkle `d`-Level Tree Path Binding Union Bound**:
    if each tree level opening error is bounded by `eps`, total `d`-level path binding error
    satisfies `∑ i : Fin d, err i ≤ d * eps`. -/
theorem verkle_depth_path_union_bound {d : ℕ} (err : Fin d → ℚ) (eps : ℚ)
    (h : ∀ i : Fin d, err i ≤ eps) :
    ∑ i : Fin d, err i ≤ (d : ℚ) * eps := by
  calc ∑ i : Fin d, err i
    ≤ ∑ _i : Fin d, eps := Finset.sum_le_sum (fun i _ => h i)
  _ = (d : ℚ) * eps := by simp

/-! ## Section 2: Caulk (CCS 2022) Sublinear Pairing-Based Lookup Arguments -/

/-- Full preprocessed table vanishing polynomial `Z_H(X) = X^N - 1`. -/
noncomputable def tableVanish {F : Type*} [CommRing F] (N : ℕ) : Polynomial F :=
  X ^ N - 1

/-- Subtable vanishing polynomial `Z_I(X) = ∏_{a ∈ I} (X - C a)`. -/
noncomputable def subtableVanish {F : Type*} [CommRing F] (I : Finset F) : Polynomial F :=
  ∏ a ∈ I, (X - C a)

private theorem prod_X_sub_C_dvd_iff {F : Type*} [Field F] [DecidableEq F]
    (I : Finset F) (P : Polynomial F) :
    (∏ a ∈ I, (X - C a)) ∣ P ↔ ∀ a ∈ I, P.eval a = 0 := by
  induction I using Finset.induction_on generalizing P with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    constructor
    · intro hdvd b hb
      rcases Finset.mem_insert.mp hb with hba | hbs
      · rw [hba]
        exact dvd_iff_isRoot.mp (dvd_trans (dvd_mul_right (X - C a) _) hdvd)
      · exact ((ih P).mp (dvd_trans (dvd_mul_left _ (X - C a)) hdvd)) b hbs
    · intro hall
      have ha0 : P.eval a = 0 := hall a (Finset.mem_insert_self a s)
      have ha_dvd : (X - C a) ∣ P := dvd_iff_isRoot.mpr ha0
      rcases ha_dvd with ⟨Q, hQ⟩
      have hQ_roots : ∀ b ∈ s, Q.eval b = 0 := by
        intro b hbs
        have hb0 : P.eval b = 0 := hall b (Finset.mem_insert_of_mem hbs)
        rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hb0
        have hba : b - a ≠ 0 := sub_ne_zero.mpr (fun h => has (h ▸ hbs))
        exact (mul_eq_zero.mp hb0).resolve_left hba
      rcases (ih Q).mpr hQ_roots with ⟨R, hR⟩
      refine ⟨R, ?_⟩
      rw [hQ, hR]
      ring

/-- **Caulk (CCS 2022) Subtable Divisibility Characterization (`I ⊆ H`)**:
    over any field `F`, `subtableVanish I ∣ tableVanish N` IF AND ONLY IF every element `a ∈ I`
    is an `N`-th root of unity (`a ^ N = 1`), certifying subtable inclusion `I ⊆ H`! -/
theorem caulk_subtable_divisibility {F : Type*} [Field F] [DecidableEq F]
    (I : Finset F) (N : ℕ) :
    subtableVanish I ∣ tableVanish N ↔ ∀ a ∈ I, a ^ N = 1 := by
  unfold subtableVanish tableVanish
  rw [prod_X_sub_C_dvd_iff]
  constructor <;> intro h a ha
  · have := h a ha
    simp only [eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at this
    exact this
  · simp only [eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
    exact h a ha

/-- **Caulk (CCS 2022) Sublinear Table-Subpolynomial Relation (`O(|I|^2)` Prover)**:
    over any field `F`, `subtableVanish I ∣ (T - C_poly)` IF AND ONLY IF `C_poly` agrees with
    the full table polynomial `T` on EVERY point `a ∈ I`! -/
theorem caulk_table_subtable_relation {F : Type*} [Field F] [DecidableEq F]
    (I : Finset F) (T C_poly : Polynomial F) :
    subtableVanish I ∣ (T - C_poly) ↔ ∀ a ∈ I, C_poly.eval a = T.eval a := by
  unfold subtableVanish
  rw [prod_X_sub_C_dvd_iff]
  constructor <;> intro h a ha
  · have := h a ha
    simp only [eval_sub, sub_eq_zero] at this
    exact this.symm
  · simp only [eval_sub, sub_eq_zero]
    exact (h a ha).symm

/-- **Caulk Zero-Knowledge Blinding Preservation**:
    blinding `Z_I' = C r1 * subtableVanish I` (`r1 ≠ 0`) and `C' = C_poly + C r2 * subtableVanish I`
    preserves BOTH subtable divisibility `Z_I' ∣ tableVanish N`, table-subtable divisibility
    `Z_I' ∣ (T - C')`, AND all evaluations `∀ a ∈ I, C'(a) = C_poly(a)`! -/
theorem caulk_blinding_preserves_relations {F : Type*} [Field F] [DecidableEq F]
    (I : Finset F) (N : ℕ) (T C_poly : Polynomial F) (r1 r2 : F) (hr1 : r1 ≠ 0)
    (hI : subtableVanish I ∣ tableVanish N)
    (hTC : subtableVanish I ∣ (T - C_poly)) :
    let Z_I' := C r1 * subtableVanish I
    let C' := C_poly + C r2 * subtableVanish I
    Z_I' ∣ tableVanish N ∧ Z_I' ∣ (T - C') ∧ ∀ a ∈ I, C'.eval a = C_poly.eval a := by
  dsimp only
  have hunit : ∀ P : Polynomial F, subtableVanish I ∣ P → (C r1 * subtableVanish I) ∣ P := by
    intro P ⟨Q, hQ⟩
    refine ⟨C r1⁻¹ * Q, ?_⟩
    rw [hQ]
    have hmul : C r1 * subtableVanish I * (C r1⁻¹ * Q) = (C r1 * C r1⁻¹) * (subtableVanish I * Q) := by
      ring
    rw [hmul, ← map_mul, mul_inv_cancel₀ hr1, map_one, one_mul]
  refine ⟨hunit _ hI, ?_, ?_⟩
  · apply hunit
    rcases hTC with ⟨Q, hQ⟩
    refine ⟨Q - C r2, ?_⟩
    have hrew : T - (C_poly + C r2 * subtableVanish I) = (T - C_poly) - C r2 * subtableVanish I := by
      ring
    rw [hrew, hQ]; ring
  · intro a ha
    have hZ0 : (subtableVanish I).eval a = 0 :=
      (prod_X_sub_C_dvd_iff I (subtableVanish I)).mp (dvd_refl _) a ha
    simp [eval_add, eval_mul, hZ0]

/-- **Caulk Unity-of-Roots Recursive-Squaring Chain (`log_2 N` Constraints)**:
    for ANY `a : F` and any sequence `u : ℕ → F` with `u 0 = a`, the `n` quadratic constraints
    `∀ i < n, u (i + 1) = (u i)^2` together with `u n = 1` hold IF AND ONLY IF
    `(∀ i ≤ n, u i = a ^ (2 ^ i)) ∧ a ^ (2 ^ n) = 1`! -/
theorem caulk_unity_squaring_chain {F : Type*} [CommRing F]
    (a : F) (n : ℕ) (u : ℕ → F) (hu0 : u 0 = a) :
    ((∀ i < n, u (i + 1) = (u i) ^ 2) ∧ u n = 1) ↔
    ((∀ i ≤ n, u i = a ^ (2 ^ i)) ∧ a ^ (2 ^ n) = 1) := by
  constructor
  · rintro ⟨hstep, hun⟩
    have hpow : ∀ i ≤ n, u i = a ^ (2 ^ i) := by
      intro i hi
      induction i with
      | zero => simpa using hu0
      | succ m ih =>
        rw [hstep m (by omega), ih (by omega), ← pow_mul, pow_succ]
    refine ⟨hpow, ?_⟩
    rw [← hpow n (le_refl n)]
    exact hun
  · rintro ⟨hpow, ha1⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [hpow (i + 1) (by omega), hpow i (by omega), ← pow_mul, pow_succ]
    · rw [hpow n (le_refl n)]
      exact ha1

end VerkleAndCaulk
