import Mathlib

/-!
# Flookup (Gabizon-Khovratovich, 2022) & Baloo (ASIACRYPT 2022) Sublinear-Prover
# Table-Independent Lookup Arguments (`O(m log^2 m)` Prover Independent of Table Size `N`)

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Flookup (2022) Subtable Vanishing Divisibility & Logarithmic-Derivative Decomposition**:
   - Subtable vanishing polynomial `Z_S(X) = ∏_{t ∈ S} (X - C t)` divides full-table `Z_T(X)`
     whenever `S ⊆ T` (`flookup_subtable_divides_full`), with explicit complementary quotient
     `Z_{T \ S}(X)` (`Z_T = Z_S * Z_{T \ S}`).
   - **Flookup Exact Logarithmic-Derivative / Product-Rule Sum Identity (`flookup_derivative_prod_rule`)**:
     `(Z_S).derivative = ∑_{t ∈ S} ∏_{u ∈ S.erase t} (X - C u)`, yielding the exact
     subtable-extraction identity `Z_S'(x) / Z_S(x) = ∑_{t ∈ S} 1 / (x - t)` for every `x ∉ S`
     (`flookup_log_deriv_eval_eq_sum_inv`)!
2. **Baloo (Zapico-Gabizon-Khovratovich-Maller-Ràfols, ASIACRYPT 2022) Sublinear Lookup Matrix**:
   - Sparse lookup expansion matrix `M : Fin m → Fin k → F` (`M i j = if idx i = j then 1 else 0`,
     row-stochastic one-hot indicator mapping witness `f : Fin m → F` into subtable `t_I : Fin k → F`).
   - **Baloo Exact Witness-Expansion Identity (`baloo_expansion_exact`)**:
     `(M · t_I)_i = t_I (idx i)` and row sums `∑_j M i j = 1`.
   - **Baloo Exact Bivariate Inner-Product Check (`baloo_bivariate_inner_prod_exact`)**:
     `∑_{i : Fin m} f_i * r^i = ∑_{j : Fin k} t_I j * (∑_{i : Fin m} M i j * r^i)`, reducing
     an `m`-entry lookup check into `k ≤ m` subtable evaluations in `O(m)` prover time independent
     of the giant table size `N`!
   - **Baloo Random-Power Linear Check Soundness (`≤ m / |F|` in `ℚ`) (`baloo_soundness_le`)**:
     if ANY witness entry `f i0 ≠ (M · t_I) i0`, at most `m / |F|` of challenges `r ∈ F`
     satisfy `∑_i f_i * r^i = ∑_j t_I j * (∑_i M i j * r^i)`!
-/

namespace BalooFlookup

open Polynomial
open scoped BigOperators

/-! ## Section 1: Flookup (2022) Subtable Vanishing Divisibility & Logarithmic Derivative -/

/-- Vanishing polynomial `Z_S(X) = ∏_{t ∈ S} (X - C t)` for a lookup table `S : Finset F`. -/
noncomputable def tableVanish {F : Type*} [CommRing F] (S : Finset F) : Polynomial F :=
  ∏ t ∈ S, (X - C t)

/-- **Flookup Subtable Divisibility (`S ⊆ T ⇒ Z_T = Z_S * Z_{T \ S}`)**:
    extracting the active subtable `S ⊆ T` of size `k ≤ m ≪ N` factors the full table's
    vanishing polynomial cleanly as `tableVanish T = tableVanish S * tableVanish (T \ S)`. -/
theorem flookup_subtable_divides_full {F : Type*} [CommRing F] [DecidableEq F]
    (S T : Finset F) (hsub : S ⊆ T) :
    tableVanish T = tableVanish S * tableVanish (T \ S) ∧ tableVanish S ∣ tableVanish T := by
  have hunion : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have hprod : tableVanish T = tableVanish S * tableVanish (T \ S) := by
    unfold tableVanish
    conv_lhs => rw [← hunion]
    rw [Finset.prod_union hdisj]
  exact ⟨hprod, ⟨tableVanish (T \ S), hprod⟩⟩

/-- **Flookup Polynomial Derivative Product-Rule Identity**:
    `derivative (tableVanish S) = ∑ t ∈ S, ∏ u ∈ S.erase t, (X - C u)`. -/
theorem flookup_derivative_prod_rule {F : Type*} [CommRing F] [DecidableEq F]
    (S : Finset F) :
    derivative (tableVanish S) = ∑ t ∈ S, ∏ u ∈ S.erase t, (X - C u) := by
  unfold tableVanish
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, derivative_mul, ih]
    have hda : derivative (X - C a) = 1 := by simp
    rw [hda, one_mul, Finset.sum_insert has, Finset.erase_insert has]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have hta : t ≠ a := fun heq => has (heq ▸ ht)
    have her : (insert a s).erase t = insert a (s.erase t) := Finset.erase_insert_of_ne hta.symm
    have hnot : a ∉ s.erase t := fun hm => has (Finset.mem_of_mem_erase hm)
    rw [her, Finset.prod_insert hnot]

private lemma eval_prod_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (x : F) :
    (∏ i ∈ s, p i).eval x = ∏ i ∈ s, (p i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, eval_mul, ih]

private lemma eval_sum_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (x : F) :
    (∑ i ∈ s, p i).eval x = ∑ i ∈ s, (p i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, eval_add, ih]

/-- **Flookup Exact Logarithmic-Derivative Partial-Fraction Identity**:
    for ANY off-table evaluation point `x ∉ S` over a field `F`,
    `(derivative (tableVanish S)).eval x / (tableVanish S).eval x = ∑ t ∈ S, (x - t)⁻¹`! -/
theorem flookup_log_deriv_eval_eq_sum_inv {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (x : F) (hx : x ∉ S) :
    (derivative (tableVanish S)).eval x / (tableVanish S).eval x = ∑ t ∈ S, (x - t)⁻¹ := by
  rw [flookup_derivative_prod_rule, eval_sum_local, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  have hxt : x - t ≠ 0 := sub_ne_zero.mpr (fun heq => hx (heq ▸ ht))
  have hZ : (tableVanish S).eval x = (x - t) * (∏ u ∈ S.erase t, (X - C u)).eval x := by
    unfold tableVanish
    rw [← Finset.mul_prod_erase S (fun u => X - C u) ht, eval_mul, eval_sub, eval_X, eval_C]
  have hprod_ne : (∏ u ∈ S.erase t, (X - C u)).eval x ≠ 0 := by
    rw [eval_prod_local, Finset.prod_ne_zero_iff]
    intro u hu
    have huS : u ∈ S := Finset.mem_of_mem_erase hu
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (fun heq => hx (heq ▸ huS))
  rw [hZ]
  field_simp [hxt, hprod_ne]

/-! ## Section 2: Baloo (ASIACRYPT 2022) Sublinear Sparse-Matrix Lookup Argument -/

/-- One-hot sparse lookup expansion matrix `M i j = if idx i = j then 1 else 0`. -/
def balooMatrix {F : Type*} [CommRing F] {m k : ℕ} (idx : Fin m → Fin k)
    (i : Fin m) (j : Fin k) : F :=
  if idx i = j then 1 else 0

/-- **Baloo Exact Row-Stochastic & Witness-Expansion Identity**:
    each row of `balooMatrix idx` sums to `1`, and `(M · t_I)_i = t_I (idx i)` for every `i : Fin m`! -/
theorem baloo_expansion_exact {F : Type*} [CommRing F] {m k : ℕ}
    (idx : Fin m → Fin k) (t_I : Fin k → F) (i : Fin m) :
    (∑ j : Fin k, balooMatrix idx i j = (1 : F)) ∧
    (∑ j : Fin k, balooMatrix idx i j * t_I j = t_I (idx i)) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_eq_single (idx i)]
    · simp [balooMatrix]
    · intro j _ hne
      have hne' : idx i ≠ j := fun h => hne h.symm
      simp [balooMatrix, hne']
    · intro hnm; exact absurd (Finset.mem_univ (idx i)) hnm
  · rw [Finset.sum_eq_single (idx i)]
    · simp [balooMatrix]
    · intro j _ hne
      have hne' : idx i ≠ j := fun h => hne h.symm
      simp [balooMatrix, hne']
    · intro hnm; exact absurd (Finset.mem_univ (idx i)) hnm

/-- **Baloo Exact Bivariate Inner-Product Check (`O(m)` Prover Independent of Table Size `N`)**:
    when `∀ i, f i = t_I (idx i)`, the random-power witness evaluation `∑ i, f i * r^i` equals
    the subtable-indexed sum `∑ j, t_I j * (∑ i, balooMatrix idx i j * r^i)` identically! -/
theorem baloo_bivariate_inner_prod_exact {F : Type*} [CommRing F] {m k : ℕ}
    (idx : Fin m → Fin k) (f : Fin m → F) (t_I : Fin k → F)
    (hmatch : ∀ i : Fin m, f i = t_I (idx i)) (r : F) :
    ∑ i : Fin m, f i * r ^ i.val =
      ∑ j : Fin k, t_I j * (∑ i : Fin m, balooMatrix idx i j * r ^ i.val) := by
  have h1 : ∀ i : Fin m, f i * r ^ i.val =
      ∑ j : Fin k, t_I j * (balooMatrix idx i j * r ^ i.val) := by
    intro i
    rw [hmatch i, ← (baloo_expansion_exact idx t_I i).2, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]

private lemma coeff_sum_local {F ι : Type*} [CommRing F] [DecidableEq ι]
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

/-- **Baloo Random-Challenge Lookup Check Soundness (`≤ m / |F|` in `ℚ`)**:
    if ANY witness entry `i0 : Fin m` disagrees with the claimed subtable lookup
    (`f i0 ≠ t_I (idx i0)`), then at most `m / |F|` of challenges `r ∈ F` satisfy
    `∑ i, f i * r^i = ∑ j, t_I j * (∑ i, balooMatrix idx i j * r^i)`! -/
theorem baloo_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m k : ℕ}
    (idx : Fin m → Fin k) (f : Fin m → F) (t_I : Fin k → F)
    (i0 : Fin m) (hbad : f i0 ≠ t_I (idx i0)) :
    ((Finset.univ.filter (fun r : F =>
        ∑ i : Fin m, f i * r ^ i.val =
        ∑ j : Fin k, t_I j * (∑ i : Fin m, balooMatrix idx i j * r ^ i.val))).card : ℚ) /
      (Fintype.card F : ℚ) ≤ (m : ℚ) / (Fintype.card F : ℚ) := by
  let P : Polynomial F := ∑ i : Fin m, C (f i - t_I (idx i)) * X ^ i.val
  have hPne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial F => q.coeff i0.val) h0
    rw [coeff_zero] at hc
    dsimp only [P] at hc
    rw [coeff_sum_local, Finset.sum_eq_single i0] at hc
    · rw [coeff_C_mul, coeff_X_pow] at hc
      simp only [↓reduceIte, mul_one] at hc
      exact sub_ne_zero.mpr hbad hc
    · intro i _ hi
      have hne : i0.val ≠ i.val := fun hv => hi (Fin.ext hv.symm)
      rw [coeff_C_mul, coeff_X_pow]
      simp only [hne, ↓reduceIte, mul_zero]
    · intro hnm; exact absurd (Finset.mem_univ i0) hnm
  have hdeg : P.natDegree ≤ m := by
    dsimp only [P]
    apply natDegree_sum_le_bound
    intro i _
    refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_X_pow_le i.val) ?_)
    have := i.isLt; omega
  have hsub : Finset.univ.filter (fun r : F =>
      ∑ i : Fin m, f i * r ^ i.val =
      ∑ j : Fin k, t_I j * (∑ i : Fin m, balooMatrix idx i j * r ^ i.val)) ⊆ P.roots.toFinset := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot]
    dsimp only [P]
    rw [eval_sum_local]
    have hrew : ∑ i : Fin m, (C (f i - t_I (idx i)) * X ^ i.val).eval r =
        (∑ i : Fin m, f i * r ^ i.val) - (∑ i : Fin m, t_I (idx i) * r ^ i.val) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [eval_mul, eval_C, eval_pow, eval_X]
      ring
    rw [hrew, hr]
    have hrhs := baloo_bivariate_inner_prod_exact idx (fun i => t_I (idx i)) t_I (fun _ => rfl) r
    rw [hrhs, sub_self]
  have hcard : (Finset.univ.filter (fun r : F =>
      ∑ i : Fin m, f i * r ^ i.val =
      ∑ j : Fin k, t_I j * (∑ i : Fin m, balooMatrix idx i j * r ^ i.val))).card ≤ m :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

end BalooFlookup
