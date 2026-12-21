import Mathlib

/-!
# Haböck (ePrint 2022) LogUp Logarithmic-Derivative Lookups &
# Eagen-Fiore-Gabizon (ePrint 2022) CQ (Cached Quotients) Sublinear Lookups

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Haböck (2022) LogUp Logarithmic-Derivative Lookup Protocol**:
   - Value-grouping rational-sum identity `logup_witness_group_sum` & `logup_table_group_sum`.
   - Single-column and multi-column batched LogUp completeness (`logup_completeness`,
     `logup_multi_column_completeness`).
   - Exact cleared-denominator LogUp error polynomial `logupErrorPoly` over the distinct-value
     set `S`: non-vanishing at any mismatched pole `-s0`, degree `≤ |S| - 1`, and exact
     soundness probability `≤ (|S| - 1) / |F|` in `ℚ` (`logup_soundness_prob_le` and
     out-of-table corollary `logup_out_of_table_soundness_le`).
2. **Eagen-Fiore-Gabizon (2022) CQ (Cached Quotients) Sublinear Preprocessed Lookups**:
   - Table-side and witness-side polynomial divisibility characterizations (`cq_table_side_iff`,
     `cq_witness_side_iff`).
   - **Cached-Quotient Sparse Linearity Theorem** (`cq_cached_quotient_linearity`): proves that
     given precomputed Lagrange quotients `L_i * T - C(t_i) * L_i = q_i * Z_H`, the prover's
     table-side quotient `Q_A = ∑_{i ∈ I} C(a_i) * q_i` satisfies the exact global identity
     `A * (T + C β) - M = Q_A * Z_H` using ONLY the `|I|` active entries (independent of `|H|`).
   - **Aurora / CQ Multiplicative-Subgroup Constant-Term Sum Check** (`subgroup_sum_eval_eq_card_mul_coeff_zero`):
     for any `P` with `natDegree P < |H|` and subgroup `H` where non-trivial powers sum to `0`,
     `∑_{ω ∈ H} P.eval ω = |H| * P.coeff 0`, linking `|H| * A(0) = |K| * B(0)` to LogUp!
-/

namespace LogUpCQ

open Polynomial
open scoped BigOperators

/-! ## Local Polynomial Finset Helpers -/

private lemma eval_sum_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (x : F) :
    (∑ i ∈ s, p i).eval x = ∑ i ∈ s, (p i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, eval_add, ih]

private lemma eval_prod_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (x : F) :
    (∏ i ∈ s, p i).eval x = ∏ i ∈ s, (p i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, eval_mul, ih]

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

private lemma natDegree_prod_X_add_C_le {F : Type*} [CommRing F] [DecidableEq F]
    (s : Finset F) :
    (∏ a ∈ s, (X + C a)).natDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have hlin : (X + C a).natDegree ≤ 1 :=
      le_trans (natDegree_add_le _ _) (max_le natDegree_X_le (by simp))
    have hadd : (X + C a).natDegree + (∏ x ∈ s, (X + C x)).natDegree ≤ s.card + 1 := by omega
    exact le_trans natDegree_mul_le hadd

private lemma prod_X_sub_C_dvd_iff {F : Type*} [Field F] [DecidableEq F]
    (H : Finset F) (P : Polynomial F) :
    (∏ a ∈ H, (X - C a)) ∣ P ↔ ∀ a ∈ H, P.eval a = 0 := by
  induction H using Finset.induction_on generalizing P with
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
      rcases dvd_iff_isRoot.mpr ha0 with ⟨Q, hQ⟩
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

/-! ## Section 1: Haböck (2022) LogUp Logarithmic-Derivative Lookup Protocol -/

/-- Witness multiplicity of value `s` inside `f : Fin M → F` (cast to `F`). -/
def witnessMult {F : Type*} [CommRing F] [DecidableEq F] {M : ℕ}
    (f : Fin M → F) (s : F) : F :=
  ((Finset.univ.filter (fun j : Fin M => f j = s)).card : F)

/-- Claimed table multiplicity sum of value `s` inside `(t, m)`. -/
def tableMult {F : Type*} [CommRing F] [DecidableEq F] {N : ℕ}
    (t m : Fin N → F) (s : F) : F :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N => t i = s), m i

/-- Grouping witness reciprocals `∑ j, (β + f j)⁻¹` by distinct values `s ∈ S`. -/
theorem logup_witness_group_sum {F : Type*} [Field F] [DecidableEq F] {M : ℕ}
    (f : Fin M → F) (S : Finset F) (hS : ∀ j : Fin M, f j ∈ S) (β : F) :
    ∑ j : Fin M, (β + f j)⁻¹ = ∑ s ∈ S, witnessMult f s / (β + s) := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
    (g := f) (f := fun j : Fin M => (β + f j)⁻¹) (fun j _ => hS j)
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro s _
  have hconst : ∑ j ∈ Finset.univ.filter (fun j : Fin M => f j = s), (β + f j)⁻¹ =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin M => f j = s), (β + s)⁻¹ := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  unfold witnessMult
  rw [div_eq_mul_inv]

/-- Grouping table weighted reciprocals `∑ i, m i / (β + t i)` by distinct values `s ∈ S`. -/
theorem logup_table_group_sum {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (t m : Fin N → F) (S : Finset F) (hS : ∀ i : Fin N, t i ∈ S) (β : F) :
    ∑ i : Fin N, m i / (β + t i) = ∑ s ∈ S, tableMult t m s / (β + s) := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
    (g := t) (f := fun i : Fin N => m i / (β + t i)) (fun i _ => hS i)
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro s _
  have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin N => t i = s), m i / (β + t i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => t i = s), m i / (β + s) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, ← Finset.sum_div]
  rfl

/-- **LogUp Completeness (Single Column)**:
    if every witness element `f j` equals `t (idx j)` and `m i` equals the fiber count
    `|{j : idx j = i}|` in `F`, then `∑ j, (β + f j)⁻¹ = ∑ i, m i / (β + t i)` for ALL `β : F`. -/
theorem logup_completeness {F : Type*} [Field F] {M N : ℕ}
    (t : Fin N → F) (f : Fin M → F) (idx : Fin M → Fin N)
    (hmatch : ∀ j : Fin M, f j = t (idx j)) (β : F) :
    ∑ j : Fin M, (β + f j)⁻¹ =
      ∑ i : Fin N, ((Finset.univ.filter (fun j : Fin M => idx j = i)).card : F) / (β + t i) := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := idx) (f := fun j : Fin M => (β + f j)⁻¹) (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro i _
  have hconst : ∑ j ∈ Finset.univ.filter (fun j : Fin M => idx j = i), (β + f j)⁻¹ =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin M => idx j = i), (β + t i)⁻¹ := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hmatch j, (Finset.mem_filter.mp hj).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **LogUp Multi-Column Batched Completeness (`L` Columns Against One Shared Table)**:
    summing `L` witness columns simultaneously requires only a single combined multiplicity column
    `m_total(i) = ∑ l, m_l(i)`. -/
theorem logup_multi_column_completeness {F : Type*} [Field F] {L M N : ℕ}
    (t : Fin N → F) (f : Fin L → Fin M → F) (idx : Fin L → Fin M → Fin N)
    (hmatch : ∀ l : Fin L, ∀ j : Fin M, f l j = t (idx l j)) (β : F) :
    ∑ l : Fin L, ∑ j : Fin M, (β + f l j)⁻¹ =
      ∑ i : Fin N,
        (∑ l : Fin L, ((Finset.univ.filter (fun j : Fin M => idx l j = i)).card : F)) / (β + t i) := by
  have hcol : ∀ l : Fin L,
      ∑ j : Fin M, (β + f l j)⁻¹ =
        ∑ i : Fin N, ((Finset.univ.filter (fun j : Fin M => idx l j = i)).card : F) / (β + t i) :=
    fun l => logup_completeness t (f l) (idx l) (hmatch l) β
  simp_rw [hcol]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_div]

/-- Cleared-denominator LogUp error polynomial over the distinct-value set `S`:
    `E(X) = ∑_{s ∈ S} (w_f(s) - w_t(s)) * ∏_{s' ∈ S \ {s}} (X + s')`. -/
noncomputable def logupErrorPoly {F : Type*} [CommRing F] [DecidableEq F] {M N : ℕ}
    (t m : Fin N → F) (f : Fin M → F) (S : Finset F) : Polynomial F :=
  ∑ s ∈ S, C (witnessMult f s - tableMult t m s) * (∏ s' ∈ S.erase s, (X + C s'))

/-- Evaluation of `logupErrorPoly` at any pole-free challenge `β` equals the product of
    `∏_{s ∈ S} (β + s)` with the LogUp fractional discrepancy. -/
theorem logupErrorPoly_eval_eq {F : Type*} [Field F] [DecidableEq F] {M N : ℕ}
    (t m : Fin N → F) (f : Fin M → F) (S : Finset F)
    (hSf : ∀ j : Fin M, f j ∈ S) (hSt : ∀ i : Fin N, t i ∈ S)
    (β : F) (hpoles : ∀ s ∈ S, β + s ≠ 0) :
    (logupErrorPoly t m f S).eval β =
      (∏ s ∈ S, (β + s)) * ((∑ j : Fin M, (β + f j)⁻¹) - ∑ i : Fin N, m i / (β + t i)) := by
  rw [logup_witness_group_sum f S hSf β, logup_table_group_sum t m S hSt β]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  unfold logupErrorPoly
  rw [eval_sum_local]
  apply Finset.sum_congr rfl
  intro s hs
  rw [eval_mul, eval_C, eval_prod_local]
  have hprod_eq : (∏ s' ∈ S, (β + s')) = (β + s) * (∏ s' ∈ S.erase s, (β + s')) :=
    (Finset.mul_prod_erase S (fun s' => β + s') hs).symm
  have hsub : witnessMult f s / (β + s) - tableMult t m s / (β + s) =
      (witnessMult f s - tableMult t m s) / (β + s) := (sub_div _ _ _).symm
  have hne : β + s ≠ 0 := hpoles s hs
  have heval_each : (∏ s' ∈ S.erase s, (X + C s').eval β) = ∏ s' ∈ S.erase s, (β + s') := by
    apply Finset.prod_congr rfl
    intro s' _
    simp
  rw [heval_each, hprod_eq, hsub]
  field_simp [hne]

/-- **Exact LogUp Soundness (`≤ (|S| - 1) / |F|` in `ℚ`)**:
    if ANY value `s0 ∈ S` has mismatched multiplicity `witnessMult f s0 ≠ tableMult t m s0`,
    then at most `|S| - 1` pole-free challenges `β ∈ F` satisfy the LogUp equation, bounding
    false-acceptance probability by `(|S| - 1) / |F|`. -/
theorem logup_soundness_prob_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {M N : ℕ}
    (t m : Fin N → F) (f : Fin M → F) (S : Finset F)
    (hSf : ∀ j : Fin M, f j ∈ S) (hSt : ∀ i : Fin N, t i ∈ S)
    (s0 : F) (hs0 : s0 ∈ S) (hmismatch : witnessMult f s0 ≠ tableMult t m s0) :
    ((Finset.univ.filter (fun β : F =>
        (∀ s ∈ S, β + s ≠ 0) ∧
        (∑ j : Fin M, (β + f j)⁻¹ = ∑ i : Fin N, m i / (β + t i)))).card : ℚ) /
      (Fintype.card F : ℚ) ≤ ((S.card - 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  have hEne : logupErrorPoly t m f S ≠ 0 := by
    intro h0
    have hev : (logupErrorPoly t m f S).eval (-s0) = 0 := by rw [h0, eval_zero]
    unfold logupErrorPoly at hev
    rw [eval_sum_local] at hev
    have hsingle :
        ∑ s ∈ S, (C (witnessMult f s - tableMult t m s) * ∏ s' ∈ S.erase s, (X + C s')).eval (-s0) =
        (witnessMult f s0 - tableMult t m s0) * ∏ s' ∈ S.erase s0, (-s0 + s') := by
      rw [Finset.sum_eq_single s0]
      · rw [eval_mul, eval_C, eval_prod_local]
        congr 1
        apply Finset.prod_congr rfl
        intro s' _
        simp
      · intro s hs hne
        rw [eval_mul, eval_prod_local]
        have hs0_mem : s0 ∈ S.erase s := Finset.mem_erase.mpr ⟨hne.symm, hs0⟩
        have hzero : ∏ s' ∈ S.erase s, (X + C s').eval (-s0) = 0 := by
          apply Finset.prod_eq_zero hs0_mem
          simp
        rw [hzero, mul_zero]
      · intro hns; exact absurd hs0 hns
    rw [hsingle] at hev
    have hdiff_ne : witnessMult f s0 - tableMult t m s0 ≠ 0 := sub_ne_zero.mpr hmismatch
    have hprod_ne : ∏ s' ∈ S.erase s0, (-s0 + s') ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro s' hs'
      have hne : s' ≠ s0 := (Finset.mem_erase.mp hs').1
      intro hsum
      apply hne
      linear_combination hsum
    exact mul_ne_zero hdiff_ne hprod_ne hev
  have hdeg : (logupErrorPoly t m f S).natDegree ≤ S.card - 1 := by
    unfold logupErrorPoly
    apply natDegree_sum_le_of_forall
    intro s hs
    have h1 := le_trans (natDegree_C_mul_le (witnessMult f s - tableMult t m s) _)
      (natDegree_prod_X_add_C_le (S.erase s))
    rw [Finset.card_erase_of_mem hs] at h1
    exact h1
  have hsub : Finset.univ.filter (fun β : F =>
        (∀ s ∈ S, β + s ≠ 0) ∧
        (∑ j : Fin M, (β + f j)⁻¹ = ∑ i : Fin N, m i / (β + t i))) ⊆
      (logupErrorPoly t m f S).roots.toFinset := by
    intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    rcases hβ with ⟨hpoles, heq⟩
    rw [Multiset.mem_toFinset, mem_roots hEne, IsRoot]
    rw [logupErrorPoly_eval_eq t m f S hSf hSt β hpoles, heq, sub_self, mul_zero]
  have hcard : (Finset.univ.filter (fun β : F =>
        (∀ s ∈ S, β + s ≠ 0) ∧
        (∑ j : Fin M, (β + f j)⁻¹ = ∑ i : Fin N, m i / (β + t i)))).card ≤ S.card - 1 :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

/-- **LogUp Out-of-Table Soundness Corollary**:
    if witness entry `f j0` does NOT appear anywhere in table `t` and its multiplicity in `f` is
    nonzero in `F`, then LogUp false acceptance is bounded by `(|S| - 1) / |F|`. -/
theorem logup_out_of_table_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {M N : ℕ}
    (t m : Fin N → F) (f : Fin M → F) (S : Finset F)
    (hSf : ∀ j : Fin M, f j ∈ S) (hSt : ∀ i : Fin N, t i ∈ S)
    (j0 : Fin M) (hnot : ∀ i : Fin N, t i ≠ f j0) (hmult_ne : witnessMult f (f j0) ≠ 0) :
    ((Finset.univ.filter (fun β : F =>
        (∀ s ∈ S, β + s ≠ 0) ∧
        (∑ j : Fin M, (β + f j)⁻¹ = ∑ i : Fin N, m i / (β + t i)))).card : ℚ) /
      (Fintype.card F : ℚ) ≤ ((S.card - 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  have htm0 : tableMult t m (f j0) = 0 := by
    unfold tableMult
    have hempty : Finset.univ.filter (fun i : Fin N => t i = f j0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _
      exact hnot i
    rw [hempty, Finset.sum_empty]
  have hmismatch : witnessMult f (f j0) ≠ tableMult t m (f j0) := by
    rw [htm0]
    exact hmult_ne
  exact logup_soundness_prob_le t m f S hSf hSt (f j0) (hSf j0) hmismatch

/-! ## Section 2: CQ (Cached Quotients, ePrint 2022) Sublinear Preprocessed Lookups -/

/-- Vanishing polynomial `Z_D(X) = ∏_{a ∈ D} (X - C a)` for any finite evaluation domain `D`. -/
noncomputable def domainVanish {F : Type*} [CommRing F] (D : Finset F) : Polynomial F :=
  ∏ a ∈ D, (X - C a)

/-- **CQ Table-Side Polynomial Relation Characterization**:
    `Z_H ∣ (A * (T + C β) - M)` iff `∀ ω ∈ H, A(ω) * (T(ω) + β) = M(ω)`. -/
theorem cq_table_side_iff {F : Type*} [Field F] [DecidableEq F]
    (H : Finset F) (A T M : Polynomial F) (β : F) :
    domainVanish H ∣ (A * (T + C β) - M) ↔ ∀ ω ∈ H, A.eval ω * (T.eval ω + β) = M.eval ω := by
  unfold domainVanish
  rw [prod_X_sub_C_dvd_iff]
  constructor <;> intro h ω hω
  · have := h ω hω
    simp only [eval_sub, eval_mul, eval_add, eval_C, sub_eq_zero] at this
    exact this
  · simp only [eval_sub, eval_mul, eval_add, eval_C, sub_eq_zero]
    exact h ω hω

/-- **CQ Witness-Side Polynomial Relation Characterization**:
    `Z_K ∣ (B * (F_poly + C β) - 1)` iff `∀ ν ∈ K, B(ν) * (F_poly(ν) + β) = 1`. -/
theorem cq_witness_side_iff {F : Type*} [Field F] [DecidableEq F]
    (K : Finset F) (B F_poly : Polynomial F) (β : F) :
    domainVanish K ∣ (B * (F_poly + C β) - 1) ↔ ∀ ν ∈ K, B.eval ν * (F_poly.eval ν + β) = 1 := by
  unfold domainVanish
  rw [prod_X_sub_C_dvd_iff]
  constructor <;> intro h ν hν
  · have := h ν hν
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_one, sub_eq_zero] at this
    exact this
  · simp only [eval_sub, eval_mul, eval_add, eval_C, eval_one, sub_eq_zero]
    exact h ν hν

/-- **CQ (Eagen-Fiore-Gabizon 2022) Cached-Quotient Sparse Linearity Theorem**:
    given precomputed Lagrange quotients `q_i` satisfying
    `L_i(X) * T(X) - C(t_i) * L_i(X) = q_i(X) * Z_H(X)` for each active index `i ∈ I`,
    if `A = ∑_{i ∈ I} C(a_i) * L_i`, `M = ∑_{i ∈ I} C(m_i) * L_i`, and `a_i * (t_i + β) = m_i`
    on `I`, then the exact global table-side quotient is the `|I|`-term sparse combination
    `Q_A = ∑_{i ∈ I} C(a_i) * q_i` (prover work `O(|I|)`, completely independent of `|H|`!). -/
theorem cq_cached_quotient_linearity {F ι : Type*} [CommRing F] [DecidableEq ι]
    (I : Finset ι) (T Z_H : Polynomial F) (L q : ι → Polynomial F) (t a m : ι → F) (β : F)
    (hcached : ∀ i ∈ I, L i * T - C (t i) * L i = q i * Z_H)
    (hmatch : ∀ i ∈ I, a i * (t i + β) = m i) :
    (∑ i ∈ I, C (a i) * L i) * (T + C β) - (∑ i ∈ I, C (m i) * L i) =
      (∑ i ∈ I, C (a i) * q i) * Z_H := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hci := hcached i hi
  have hmi := hmatch i hi
  have hLT : L i * T = C (t i) * L i + q i * Z_H := sub_eq_iff_eq_add'.mp hci
  have hC : C (m i) = C (a i) * (C (t i) + C β) := by
    rw [← hmi, map_mul, map_add]
  calc C (a i) * L i * (T + C β) - C (m i) * L i
      = C (a i) * (L i * T) + C (a i) * C β * L i - C (a i) * (C (t i) + C β) * L i := by
          rw [hC]; ring
    _ = C (a i) * (C (t i) * L i + q i * Z_H) + C (a i) * C β * L i -
          C (a i) * (C (t i) + C β) * L i := by rw [hLT]
    _ = C (a i) * q i * Z_H := by ring

/-- **Aurora / CQ Multiplicative-Subgroup Constant-Term Sum Identity**:
    if `H` is a finite subgroup of `Fˣ` (encoded as `H : Finset F` where `∑_{ω ∈ H} ω^k = 0` for
    all `1 ≤ k < H.card`), then for every polynomial `P` of degree `< H.card`,
    `∑_{ω ∈ H} P.eval ω = |H| * P.coeff 0`.
    This directly equates the CQ pairing constant-term check `|H| * A(0) = |K| * B(0)` to the
    LogUp sum check `∑_{ω ∈ H} A(ω) = ∑_{ν ∈ K} B(ν)`. -/
theorem subgroup_sum_eval_eq_card_mul_coeff_zero {F : Type*} [CommRing F]
    (H : Finset F) (P : Polynomial F) (hdeg : P.natDegree < H.card)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < H.card → ∑ ω ∈ H, ω ^ k = 0) :
    ∑ ω ∈ H, P.eval ω = (H.card : F) * P.coeff 0 := by
  have heval_exp : ∀ ω : F, P.eval ω = ∑ k ∈ Finset.range H.card, P.coeff k * ω ^ k := by
    intro ω
    rw [eval_eq_sum_range' hdeg]
  simp_rw [heval_exp]
  rw [Finset.sum_comm]
  have hpos : 0 < H.card := by omega
  have hmem0 : 0 ∈ Finset.range H.card := Finset.mem_range.mpr hpos
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0
    have hklt : k < H.card := Finset.mem_range.mp hk
    have hk1 : 1 ≤ k := by omega
    rw [← Finset.mul_sum, hvanish k hk1 hklt, mul_zero]
  · intro hnm; exact absurd hmem0 hnm

end LogUpCQ
