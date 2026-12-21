import Mathlib

/-!
# Marlin (EUROCRYPT 2020) Holographic Preprocessing SNARK:
# Univariate Sum-Check Over Multiplicative Subgroups, `O(1)` Lagrange Kernel, & Lincheck

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Marlin Univariate Sum-Check Over Multiplicative Subgroups `H`**:
   - Constant-term sum identity `subgroup_sum_eval_eq_card_mul_coeff_zero`:
     for `deg P < |H|` and subgroup `H` (`∑_{a ∈ H} a^k = 0` for `1 ≤ k < |H|`),
     `∑_{a ∈ H} P.eval a = |H| * P.coeff 0`.
   - **Full Marlin Univariate Sum-Check Completeness (`marlin_univariate_sumcheck_completeness`)**:
     for ANY polynomial `f = C (σ / |H|) + X * g + h * Z_H` with `(X * g).natDegree < |H|` and
     `∀ a ∈ H, Z_H.eval a = 0`, `∑_{a ∈ H} f.eval a = σ`!
   - **Exact Bidirectional Characterization (`marlin_univariate_sumcheck_iff`)**:
     for `f.natDegree < |H|` and `(|H| : F) ≠ 0`,
     `∑_{a ∈ H} f.eval a = σ ↔ ∃ g, (X * g).natDegree < |H| ∧ f = C (σ / |H|) + X * g`.
2. **Marlin `O(1)`-Evaluated Multiplicative-Subgroup Lagrange Kernel `L_a(X) = (a / N) * (X^N - 1) / (X - a)`**:
   - Exact polynomial factorization `(X - C a) * Q_a(X) = X^N - 1` for every `N`-th root of unity `a`
     (`marlin_vanish_factor_at_root`).
   - Exact Kronecker evaluation: `L_a(a) = 1` (`marlin_lagrange_self`) and `L_a(b) = 0` for any
     other `N`-th root `b ≠ a` (`marlin_lagrange_other`).
   - Exact `O(1)` closed-form off-domain evaluation: `(x - a) * L_a(x) = (a / N) * (x^N - 1)`
     (`marlin_lagrange_o1_eval`).
3. **Marlin Holographic Sparse Matrix Indexing & Lincheck Reduction**:
   - Exact sparse-to-dense bivariate Lagrange evaluation `marlin_holographic_sparse_matrix_exact`
     (`O(K)` instead of `O(|H|^2)`).
   - Exact Lincheck sum-check reduction `marlin_lincheck_exact`:
     `∑_{x ∈ H} (∑_{y ∈ H} M(x, y) * z(y)) * L_x(α) = ∑_{y ∈ H} (∑_{x ∈ H} M(x, y) * L_x(α)) * z(y)`.
-/

namespace MarlinAHP

open Polynomial
open scoped BigOperators

/-! ## Section 1: Marlin Univariate Sum-Check Over Multiplicative Subgroups -/

/-- Multiplicative-subgroup constant-term sum identity:
    if `∑_{a ∈ H} a^k = 0` for `1 ≤ k < H.card`, then `∑_{a ∈ H} P.eval a = |H| * P.coeff 0`
    for every `P` with `P.natDegree < H.card`. -/
theorem subgroup_sum_eval_eq_card_mul_coeff_zero {F : Type*} [CommRing F]
    (H : Finset F) (P : Polynomial F) (hdeg : P.natDegree < H.card)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < H.card → ∑ a ∈ H, a ^ k = 0) :
    ∑ a ∈ H, P.eval a = (H.card : F) * P.coeff 0 := by
  have heval_exp : ∀ a : F, P.eval a = ∑ k ∈ Finset.range H.card, P.coeff k * a ^ k :=
    fun a => eval_eq_sum_range' hdeg a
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

/-- **Marlin (EUROCRYPT 2020) Full Univariate Sum-Check Completeness**:
    for ANY polynomial `f` decomposing as `f = C (σ / |H|) + X * g + h * Z_H` where
    `Z_H` vanishes on `H` and `(X * g).natDegree < |H|` (`(|H| : F) ≠ 0`),
    the sum of `f` over `H` equals `σ` identically! -/
theorem marlin_univariate_sumcheck_completeness {F : Type*} [Field F]
    (H : Finset F) (hHne : (H.card : F) ≠ 0) (_hHpos : 0 < H.card)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < H.card → ∑ a ∈ H, a ^ k = 0)
    (f g h Z_H : Polynomial F) (σ : F)
    (hZ : ∀ a ∈ H, Z_H.eval a = 0)
    (hgdeg : (X * g).natDegree < H.card)
    (hdecomp : f = C (σ / (H.card : F)) + X * g + h * Z_H) :
    ∑ a ∈ H, f.eval a = σ := by
  have heval : ∀ a ∈ H, f.eval a = σ / (H.card : F) + (X * g).eval a := by
    intro a ha
    rw [hdecomp]
    simp only [eval_add, eval_mul, eval_C, hZ a ha, mul_zero, add_zero]
  rw [Finset.sum_congr rfl heval, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [subgroup_sum_eval_eq_card_mul_coeff_zero H (X * g) hgdeg hvanish]
  have hc0 : (X * g).coeff 0 = 0 := by simp
  rw [hc0, mul_zero, add_zero, mul_div_cancel₀ _ hHne]

/-- **Marlin Univariate Sum-Check Bidirectional Characterization (`deg f < |H|`)**:
    for `f.natDegree < |H|` (`(|H| : F) ≠ 0`), `∑_{a ∈ H} f.eval a = σ` IF AND ONLY IF
    `f = C (σ / |H|) + X * g` for some `g` with `(X * g).natDegree < |H|`. -/
theorem marlin_univariate_sumcheck_iff {F : Type*} [Field F]
    (H : Finset F) (hHne : (H.card : F) ≠ 0) (hHpos : 0 < H.card)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < H.card → ∑ a ∈ H, a ^ k = 0)
    (f : Polynomial F) (hfdeg : f.natDegree < H.card) (σ : F) :
    (∑ a ∈ H, f.eval a = σ) ↔
      ∃ g : Polynomial F, (X * g).natDegree < H.card ∧ f = C (σ / (H.card : F)) + X * g := by
  constructor
  · intro hsum
    rw [subgroup_sum_eval_eq_card_mul_coeff_zero H f hfdeg hvanish] at hsum
    have hf0 : f.coeff 0 = σ / (H.card : F) := by
      rw [eq_div_iff hHne, mul_comm]
      exact hsum
    refine ⟨f.divX, ?_, ?_⟩
    · have hEq : X * f.divX = f - C (f.coeff 0) := by
        have h := X_mul_divX_add f
        linear_combination h
      rw [hEq]
      have hle : (f - C (f.coeff 0)).natDegree ≤ max f.natDegree (C (f.coeff 0)).natDegree :=
        natDegree_sub_le _ _
      have hc0deg : (C (f.coeff 0)).natDegree = 0 := natDegree_C _
      rw [hc0deg] at hle
      omega
    · have h := X_mul_divX_add f
      rw [← hf0]
      linear_combination -h
  · rintro ⟨g, hgdeg, hdecomp⟩
    exact marlin_univariate_sumcheck_completeness H hHne hHpos hvanish f g 0 0 σ
      (fun _ _ => eval_zero) hgdeg (by simpa using hdecomp)

/-! ## Section 2: Marlin O(1)-Evaluated Multiplicative-Subgroup Lagrange Kernel -/

/-- Quotient polynomial `Q_a(X) = ∑_{k < N} a^(N - 1 - k) * X^k = (X^N - 1) / (X - a)` for `a^N = 1`. -/
noncomputable def subgroupQuotPoly {F : Type*} [CommRing F] (N : ℕ) (a : F) : Polynomial F :=
  ∑ k ∈ Finset.range N, C (a ^ (N - 1 - k)) * X ^ k

private lemma eval_sum_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (x : F) :
    (∑ i ∈ s, p i).eval x = ∑ i ∈ s, (p i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, eval_add, ih]

/-- **Exact Vanishing-Polynomial Factorization at Any `N`-th Root of Unity**:
    if `a ^ N = 1` (`1 ≤ N`), then `(X - C a) * subgroupQuotPoly N a = X ^ N - 1`. -/
theorem marlin_vanish_factor_at_root {F : Type*} [CommRing F] (N : ℕ) (hN : 1 ≤ N)
    (a : F) (ha : a ^ N = 1) :
    (X - C a) * subgroupQuotPoly N a = X ^ N - 1 := by
  unfold subgroupQuotPoly
  have htel : ∀ m : ℕ, 1 ≤ m →
      (X - C a) * (∑ k ∈ Finset.range m, C (a ^ (m - 1 - k)) * X ^ k) = X ^ m - C (a ^ m) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp
      | succ m' =>
        have hprev := ih (by omega)
        simp only [Nat.add_sub_cancel] at hprev
        rw [Finset.sum_range_succ]
        have hzero : m' + 1 + 1 - 1 - (m' + 1) = 0 := by omega
        rw [hzero, pow_zero, map_one, one_mul]
        have hshift :
            (∑ k ∈ Finset.range (m' + 1), C (a ^ (m' + 1 - k)) * X ^ k) =
            C a * ∑ k ∈ Finset.range (m' + 1), C (a ^ (m' - k)) * X ^ k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hklt : k < m' + 1 := Finset.mem_range.mp hk
          have hexp : m' + 1 - k = (m' - k) + 1 := by omega
          rw [hexp, pow_succ', map_mul, mul_assoc]
        have hsub : m' + 1 + 1 - 1 = m' + 1 := by omega
        have hrew : (∑ k ∈ Finset.range (m' + 1), C (a ^ (m' + 1 + 1 - 1 - k)) * X ^ k) =
            ∑ k ∈ Finset.range (m' + 1), C (a ^ (m' + 1 - k)) * X ^ k := by
          apply Finset.sum_congr rfl; intro k _; rw [hsub]
        rw [hrew, hshift, mul_add]
        calc (X - C a) * (C a * ∑ k ∈ Finset.range (m' + 1), C (a ^ (m' - k)) * X ^ k) +
              (X - C a) * X ^ (m' + 1)
            = C a * ((X - C a) * ∑ k ∈ Finset.range (m' + 1), C (a ^ (m' - k)) * X ^ k) +
                (X - C a) * X ^ (m' + 1) := by ring
          _ = C a * (X ^ (m' + 1) - C (a ^ (m' + 1))) + (X - C a) * X ^ (m' + 1) := by rw [hprev]
          _ = X ^ (m' + 2) - C (a ^ (m' + 2)) := by
                rw [pow_succ' a (m' + 1), map_mul, pow_succ' X (m' + 1)]
                ring
  rw [htel N hN, ha, map_one]

/-- Normalized Marlin Lagrange basis polynomial `L_a(X) = C (a / N) * subgroupQuotPoly N a`. -/
noncomputable def marlinLagrange {F : Type*} [Field F] (N : ℕ) (a : F) : Polynomial F :=
  C (a / (N : F)) * subgroupQuotPoly N a

/-- **Marlin Normalized Subgroup Lagrange Self-Evaluation (`L_a(a) = 1`)**:
    for `a ^ N = 1` (`1 ≤ N`, `(N : F) ≠ 0`), `(marlinLagrange N a).eval a = 1`. -/
theorem marlin_lagrange_self {F : Type*} [Field F] (N : ℕ) (hN : 1 ≤ N)
    (hNne : (N : F) ≠ 0) (a : F) (ha : a ^ N = 1) :
    (marlinLagrange N a).eval a = 1 := by
  unfold marlinLagrange subgroupQuotPoly
  rw [eval_mul, eval_C, eval_sum_local]
  have hterm : ∀ k ∈ Finset.range N, (C (a ^ (N - 1 - k)) * X ^ k).eval a = a ^ (N - 1) := by
    intro k hk
    have hklt : k < N := Finset.mem_range.mp hk
    rw [eval_mul, eval_C, eval_pow, eval_X, ← pow_add]
    have hexp : N - 1 - k + k = N - 1 := by omega
    rw [hexp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have haN : a * a ^ (N - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hN, ha]
  calc a / (N : F) * ((N : F) * a ^ (N - 1))
      = ((N : F) / (N : F)) * (a * a ^ (N - 1)) := by ring
    _ = 1 * 1 := by rw [div_self hNne, haN]
    _ = 1 := one_mul 1

/-- **Marlin Normalized Subgroup Lagrange Off-Root Vanishing (`L_a(b) = 0` for `b ≠ a`)**:
    if `a^N = 1`, `b^N = 1`, and `b ≠ a`, then `(marlinLagrange N a).eval b = 0`. -/
theorem marlin_lagrange_other {F : Type*} [Field F] (N : ℕ) (hN : 1 ≤ N)
    (a b : F) (ha : a ^ N = 1) (hb : b ^ N = 1) (hne : b ≠ a) :
    (marlinLagrange N a).eval b = 0 := by
  have hfac := congrArg (fun P : Polynomial F => P.eval b) (marlin_vanish_factor_at_root N hN a ha)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_one, hb, sub_self] at hfac
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hne
  have hQ0 : (subgroupQuotPoly N a).eval b = 0 := (mul_eq_zero.mp hfac).resolve_left hba
  unfold marlinLagrange
  rw [eval_mul, hQ0, mul_zero]

/-- **Marlin `O(1)` Off-Domain Lagrange Evaluation Identity**:
    for ANY `x : F` (`a^N = 1`), `(x - a) * (marlinLagrange N a).eval x = (a / N) * (x^N - 1)`. -/
theorem marlin_lagrange_o1_eval {F : Type*} [Field F] (N : ℕ) (hN : 1 ≤ N)
    (a x : F) (ha : a ^ N = 1) :
    (x - a) * (marlinLagrange N a).eval x = (a / (N : F)) * (x ^ N - 1) := by
  have hfac := congrArg (fun P : Polynomial F => P.eval x) (marlin_vanish_factor_at_root N hN a ha)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_one] at hfac
  unfold marlinLagrange
  rw [eval_mul, eval_C]
  calc (x - a) * (a / (N : F) * (subgroupQuotPoly N a).eval x)
      = (a / (N : F)) * ((x - a) * (subgroupQuotPoly N a).eval x) := by ring
    _ = (a / (N : F)) * (x ^ N - 1) := by rw [hfac]

/-! ## Section 3: Marlin Holographic Sparse Matrix Indexing & Lincheck Reduction -/

/-- Dense `H × H` matrix reconstructed from a `K`-entry sparse table `(row, col, val)`. -/
def sparseMatrixH {F : Type*} [CommRing F] [DecidableEq F] {K : ℕ}
    (row col : Fin K → F) (val : Fin K → F) (x y : F) : F :=
  ∑ k : Fin K, if row k = x ∧ col k = y then val k else 0

/-- **Marlin Holographic Sparse Matrix Indexing Exactness (`O(K)` vs `O(|H|^2)`)**:
    evaluating the bivariate Lagrange extension of a `K`-nonzero sparse matrix supported on `H × H`
    at `(α, β)` equals the `K`-term sparse sum `∑ k, val_k * L_{row_k}(α) * L_{col_k}(β)`. -/
theorem marlin_holographic_sparse_matrix_exact {F : Type*} [Field F] [DecidableEq F] {K : ℕ}
    (H : Finset F) (N : ℕ) (row col : Fin K → F) (val : Fin K → F)
    (hrow : ∀ k : Fin K, row k ∈ H) (hcol : ∀ k : Fin K, col k ∈ H) (α β : F) :
    ∑ x ∈ H, ∑ y ∈ H,
        sparseMatrixH row col val x y * (marlinLagrange N x).eval α * (marlinLagrange N y).eval β =
      ∑ k : Fin K, val k * (marlinLagrange N (row k)).eval α * (marlinLagrange N (col k)).eval β := by
  unfold sparseMatrixH
  have h1 : ∀ x y : F,
      (∑ k : Fin K, if row k = x ∧ col k = y then val k else 0) *
        (marlinLagrange N x).eval α * (marlinLagrange N y).eval β =
      ∑ k : Fin K, if row k = x ∧ col k = y then
        val k * (marlinLagrange N x).eval α * (marlinLagrange N y).eval β else 0 := by
    intro x y
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  simp_rw [h1]
  trans (∑ x ∈ H, ∑ k : Fin K, ∑ y ∈ H,
      if row k = x ∧ col k = y then
        val k * (marlinLagrange N x).eval α * (marlinLagrange N y).eval β else 0)
  · apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_comm
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single (row k)]
    · rw [Finset.sum_eq_single (col k)]
      · simp
      · intro y _ hne
        have hne' : col k ≠ y := fun h => hne h.symm
        simp [hne']
      · intro hnm; exact absurd (hcol k) hnm
    · intro x _ hne
      have hne' : row k ≠ x := fun h => hne h.symm
      simp [hne']
    · intro hnm; exact absurd (hrow k) hnm

/-- **Marlin Lincheck Bilinear Reduction**:
    the Lagrange evaluation of `(M · z)` at `α` reduces identically to the univariate sum over `H`
    of `(∑_{x ∈ H} M(x, y) * L_x(α)) * z(y)`. -/
theorem marlin_lincheck_exact {F : Type*} [Field F]
    (H : Finset F) (N : ℕ) (M : F → F → F) (z : F → F) (α : F) :
    ∑ x ∈ H, (∑ y ∈ H, M x y * z y) * (marlinLagrange N x).eval α =
      ∑ y ∈ H, (∑ x ∈ H, M x y * (marlinLagrange N x).eval α) * z y := by
  have h1 : ∀ x : F, (∑ y ∈ H, M x y * z y) * (marlinLagrange N x).eval α =
      ∑ y ∈ H, M x y * (marlinLagrange N x).eval α * z y := by
    intro x
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_mul]

end MarlinAHP
