import Mathlib

/-!
# HyperNova (CRYPTO 2024) Customizable Constraint Systems (CCS) & Multi-Instance Folding
# plus ProtoGalaxy (2023) k-to-1 Lagrange Folding Identities

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **CCS (Customizable Constraint Systems — Setty-Thaler-Wahby, CRYPTO 2024)**:
   - General `t`-matrix, `q`-multiset high-degree CCS satisfiability predicate `ccsSat`.
   - Exact embeddings of **R1CS** (`r1cs_iff_ccs`) and **PLONK gates** (`plonk_gate_iff_ccs`)
     into CCS with zero overhead.
2. **Linearized CCS (LCCS) & HyperNova Sum-Check Folding (Kothapalli-Setty, CRYPTO 2024)**:
   - Multilinear extension `mle` and linear matrix-vector folding `mle_matVec_linear`.
   - Exact `k`-instance homomorphic LCCS folding (`lccs_multi_fold_exact`).
   - Exact **HyperNova CCS + LCCS Combined Sum-Check Completeness**
     (`hypernova_sumcheck_completeness`): proves
     `∑_x ((∑_j γ^j * eq̃(rx, x) * (M_j z1)_x) + γ^t * eq̃(β, x) * ccsEval(z2, x)) = ∑_j γ^j * v_j`.
   - Exact **HyperNova Post-Sumcheck Cross-Term-Free Folding** (`hypernova_post_sumcheck_fold_exact`):
     folding `(z1, σ_j)` and `(z2, θ_j)` with challenge `ρ` yields `σ_j + ρ * θ_j` with ZERO
     cross-term commitments for arbitrary degree `d`.
   - Exact **Random-Challenge Folding Soundness (`≤ 1 / |F|` in `ℚ`)** (`hypernova_rho_soundness_le`)
     and **`γ`-Batching Soundness (`≤ t / |F|` in `ℚ`)** (`hypernova_gamma_batch_soundness_le`).
3. **ProtoGalaxy (Eagen-Gabizon 2023) `k`-to-`1` Lagrange Folding Interpolation**:
   - Exact Lagrange basis evaluation on distinct domain points (`pgLagrange_eval`) and
     `k`-instance witness interpolation (`protogalaxy_witness_interp_exact`).
-/

namespace HyperNovaCCS

open Polynomial
open scoped BigOperators

/-! ## Section 1: Customizable Constraint Systems (CCS) & R1CS / PLONK Embeddings -/

/-- Matrix-vector product `(M · z)_x = ∑_y M(x, y) * z(y)`. -/
def matVec {F : Type*} [CommRing F] {m n : ℕ}
    (M : (Fin m → Bool) → (Fin n → Bool) → F) (z : (Fin n → Bool) → F)
    (x : Fin m → Bool) : F :=
  ∑ y : Fin n → Bool, M x y * z y

/-- Linearity of matrix-vector product in `z`. -/
theorem matVec_add_smul {F : Type*} [CommRing F] {m n : ℕ}
    (M : (Fin m → Bool) → (Fin n → Bool) → F) (z1 z2 : (Fin n → Bool) → F) (ρ : F)
    (x : Fin m → Bool) :
    matVec M (fun y => z1 y + ρ * z2 y) x = matVec M z1 x + ρ * matVec M z2 x := by
  unfold matVec
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- General CCS constraint residual at row `x`:
    `∑_{i : Fin q} c_i * ∏_{j ∈ S_i} (M_j · z)_x`. -/
def ccsRowEval {F : Type*} [CommRing F] {m n t q : ℕ}
    (M : Fin t → (Fin m → Bool) → (Fin n → Bool) → F)
    (c : Fin q → F) (S : Fin q → List (Fin t))
    (z : (Fin n → Bool) → F) (x : Fin m → Bool) : F :=
  ∑ i : Fin q, c i * ((S i).map (fun j => matVec (M j) z x)).prod

/-- CCS satisfiability predicate: every row `x ∈ {0, 1}^m` evaluates to `0`. -/
def ccsSat {F : Type*} [CommRing F] {m n t q : ℕ}
    (M : Fin t → (Fin m → Bool) → (Fin n → Bool) → F)
    (c : Fin q → F) (S : Fin q → List (Fin t))
    (z : (Fin n → Bool) → F) : Prop :=
  ∀ x : Fin m → Bool, ccsRowEval M c S z x = 0

/-- **Exact R1CS-to-CCS Embedding**:
    R1CS `(Az)_x * (Bz)_x = (Cz)_x` is identically equivalent to CCS with
    `t = 3`, `q = 2`, `c = [1, -1]`, `S = [[0, 1], [2]]`. -/
theorem r1cs_iff_ccs {F : Type*} [CommRing F] {m n : ℕ}
    (A B C : (Fin m → Bool) → (Fin n → Bool) → F) (z : (Fin n → Bool) → F) :
    (∀ x, matVec A z x * matVec B z x = matVec C z x) ↔
      ccsSat (t := 3) (q := 2)
        ![A, B, C] ![1, -1] ![[0, 1], [2]] z := by
  unfold ccsSat ccsRowEval
  constructor <;> intro h x
  · have hx := h x
    simp [Fin.sum_univ_two, hx]
  · have hx := h x
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      one_mul, mul_one, neg_mul] at hx
    linear_combination hx

/-- **Exact PLONK Custom-Gate-to-CCS Embedding**:
    for any row-wise selector tuple `(qL, qR, qO, qM, qC)` and wire assignments `(a, b, c_w)`,
    the PLONK gate equation `qL*a + qR*b + qO*c_w + qM*a*b + qC = 0` is identically equivalent
    to a degree-2 CCS row evaluation with `q = 5` terms. -/
theorem plonk_gate_iff_ccs {F : Type*} [CommRing F]
    (qL qR qO qM qC a b c_w : F) :
    qL * a + qR * b + qO * c_w + qM * a * b + qC = 0 ↔
      ∑ i : Fin 5,
        (![qL, qR, qO, qM, qC] i) *
        ((![[a], [b], [c_w], [a, b], ([] : List F)] i)).prod = 0 := by
  simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, List.prod_cons, List.prod_nil, mul_one]
  constructor <;> intro h <;> linear_combination h

/-! ## Section 2: Linearized CCS (LCCS) & HyperNova Sum-Check Folding -/

/-- Boolean hypercube embedding `{0, 1}^m → F^m`. -/
def boolVec {F : Type*} [Zero F] [One F] {m : ℕ} (b : Fin m → Bool) : Fin m → F :=
  fun i => if b i then 1 else 0

/-- Multilinear equality indicator `eq̃(r, x) = ∏ i, (r_i * x_i + (1 - r_i) * (1 - x_i))`. -/
def eqPoly {F : Type*} [CommRing F] {m : ℕ} (r x : Fin m → F) : F :=
  ∏ i : Fin m, (r i * x i + (1 - r i) * (1 - x i))

/-- Multilinear extension `f̃(r) = ∑_{x ∈ {0, 1}^m} f(x) * eq̃(r, x)`. -/
def mle {F : Type*} [CommRing F] {m : ℕ} (f : (Fin m → Bool) → F) (r : Fin m → F) : F :=
  ∑ x : Fin m → Bool, f x * eqPoly r (boolVec x)

/-- Linearized CCS (LCCS) satisfiability: witness `z` satisfies evaluations `v_j = mle (M_j · z) rx`. -/
def lccsSat {F : Type*} [CommRing F] {m n t : ℕ}
    (M : Fin t → (Fin m → Bool) → (Fin n → Bool) → F)
    (rx : Fin m → F) (v : Fin t → F) (z : (Fin n → Bool) → F) : Prop :=
  ∀ j : Fin t, mle (matVec (M j) z) rx = v j

/-- Linearity of `mle (matVec M z) rx` with respect to arbitrary `k`-fold witness combinations. -/
theorem mle_matVec_linear_comb {F : Type*} [CommRing F] {m n k : ℕ}
    (M : (Fin m → Bool) → (Fin n → Bool) → F)
    (ρ : Fin k → F) (z : Fin k → (Fin n → Bool) → F) (rx : Fin m → F) :
    mle (matVec M (fun y => ∑ i : Fin k, ρ i * z i y)) rx =
      ∑ i : Fin k, ρ i * mle (matVec M (z i)) rx := by
  unfold mle matVec
  have hrow : ∀ x : Fin m → Bool,
      (∑ y : Fin n → Bool, M x y * ∑ i : Fin k, ρ i * z i y) * eqPoly rx (boolVec x) =
      ∑ i : Fin k, ρ i * ((∑ y : Fin n → Bool, M x y * z i y) * eqPoly rx (boolVec x)) := by
    intro x
    trans ((∑ i : Fin k, ρ i * ∑ y : Fin n → Bool, M x y * z i y) * eqPoly rx (boolVec x))
    · congr 1
      have hswap : (∑ y : Fin n → Bool, M x y * ∑ i : Fin k, ρ i * z i y) =
          ∑ y : Fin n → Bool, ∑ i : Fin k, ρ i * (M x y * z i y) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hswap, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
  simp_rw [hrow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- **Multi-Instance Homomorphic LCCS Folding Completeness**:
    folding `k` satisfied LCCS instances `(rx, v_i)` at a shared point `rx` with weights `ρ_i`
    yields a satisfied LCCS instance `(rx, ∑_i ρ_i * v_i)` for `z_fold = ∑_i ρ_i * z_i`. -/
theorem lccs_multi_fold_exact {F : Type*} [CommRing F] {m n t k : ℕ}
    (M : Fin t → (Fin m → Bool) → (Fin n → Bool) → F)
    (rx : Fin m → F) (ρ : Fin k → F)
    (v : Fin k → Fin t → F) (z : Fin k → (Fin n → Bool) → F)
    (hsat : ∀ i : Fin k, lccsSat M rx (v i) (z i)) :
    lccsSat M rx (fun j => ∑ i : Fin k, ρ i * v i j) (fun y => ∑ i : Fin k, ρ i * z i y) := by
  intro j
  rw [mle_matVec_linear_comb]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsat i j]

/-- HyperNova combined CCS + LCCS sum-check summand at row `x ∈ {0, 1}^m`:
    `g(x) = (∑_{j < t} γ^j * eq̃(rx, x) * (M_j · z1)_x) + γ^t * eq̃(β, x) * ccsRowEval(z2, x)`. -/
def hypernovaSumcheckTerm {F : Type*} [CommRing F] {m n t q : ℕ}
    (M : Fin t → (Fin m → Bool) → (Fin n → Bool) → F)
    (c : Fin q → F) (S : Fin q → List (Fin t))
    (rx β : Fin m → F) (γ : F)
    (z1 z2 : (Fin n → Bool) → F) (x : Fin m → Bool) : F :=
  (∑ j : Fin t, γ ^ j.val * (eqPoly rx (boolVec x) * matVec (M j) z1 x)) +
    γ ^ t * (eqPoly β (boolVec x) * ccsRowEval M c S z2 x)

/-- **HyperNova (CRYPTO 2024) CCS + LCCS Combined Sum-Check Completeness**:
    if `z1` satisfies LCCS `(rx, v)` and `z2` satisfies CCS, then the sum of `hypernovaSumcheckTerm`
    over `x ∈ {0, 1}^m` equals `∑_{j : Fin t} γ^j * v j` for EVERY challenge `(γ, β)`. -/
theorem hypernova_sumcheck_completeness {F : Type*} [CommRing F] {m n t q : ℕ}
    (M : Fin t → (Fin m → Bool) → (Fin n → Bool) → F)
    (c : Fin q → F) (S : Fin q → List (Fin t))
    (rx β : Fin m → F) (γ : F) (v : Fin t → F) (z1 z2 : (Fin n → Bool) → F)
    (hlccs : lccsSat M rx v z1) (hccs : ccsSat M c S z2) :
    ∑ x : Fin m → Bool, hypernovaSumcheckTerm M c S rx β γ z1 z2 x =
      ∑ j : Fin t, γ ^ j.val * v j := by
  unfold hypernovaSumcheckTerm
  rw [Finset.sum_add_distrib]
  have hzero : ∑ x : Fin m → Bool, γ ^ t * (eqPoly β (boolVec x) * ccsRowEval M c S z2 x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [hccs x, mul_zero, mul_zero]
  rw [hzero, add_zero, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  congr 1
  have hcomm : ∑ x : Fin m → Bool, eqPoly rx (boolVec x) * matVec (M j) z1 x =
      mle (matVec (M j) z1) rx := by
    unfold mle
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hcomm, hlccs j]

/-- **HyperNova Post-Sumcheck Cross-Term-Free Folding Exactness**:
    given sum-check endpoint evaluations `σ_j = mle (M_j · z1) rx'` and `θ_j = mle (M_j · z2) rx'`,
    the folded witness `z1 + ρ • z2` satisfies LCCS `(rx', σ + ρ • θ)` with ZERO cross-term error
    vectors regardless of CCS gate degree `d`. -/
theorem hypernova_post_sumcheck_fold_exact {F : Type*} [CommRing F] {m n t : ℕ}
    (M : Fin t → (Fin m → Bool) → (Fin n → Bool) → F)
    (rx' : Fin m → F) (ρ : F) (σ θ : Fin t → F) (z1 z2 : (Fin n → Bool) → F)
    (h1 : lccsSat M rx' σ z1) (h2 : lccsSat M rx' θ z2) :
    lccsSat M rx' (fun j => σ j + ρ * θ j) (fun y => z1 y + ρ * z2 y) := by
  intro j
  unfold mle
  have hterm : ∀ x : Fin m → Bool,
      matVec (M j) (fun y => z1 y + ρ * z2 y) x * eqPoly rx' (boolVec x) =
      matVec (M j) z1 x * eqPoly rx' (boolVec x) +
        ρ * (matVec (M j) z2 x * eqPoly rx' (boolVec x)) := by
    intro x
    rw [matVec_add_smul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  change mle (matVec (M j) z1) rx' + ρ * mle (matVec (M j) z2) rx' = σ j + ρ * θ j
  rw [h1 j, h2 j]

/-- **HyperNova Post-Sumcheck `ρ`-Folding Exact Soundness (`≤ 1 / |F|` in `ℚ`)**:
    if either `e1 ≠ 0` or `e2 ≠ 0` (witness evaluation mismatch), at most `1` folding challenge
    `ρ ∈ F` makes `e1 + ρ * e2 = 0` (or `0` challenges if `e2 = 0, e1 ≠ 0`). -/
theorem hypernova_rho_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (e1 e2 : F) (hne : e1 ≠ 0 ∨ e2 ≠ 0) :
    ((Finset.univ.filter (fun ρ : F => e1 + ρ * e2 = 0)).card : ℚ) /
      (Fintype.card F : ℚ) ≤ (1 : ℚ) / (Fintype.card F : ℚ) := by
  have hcard : (Finset.univ.filter (fun ρ : F => e1 + ρ * e2 = 0)).card ≤ 1 := by
    by_cases h2 : e2 = 0
    · have h1 : e1 ≠ 0 := hne.resolve_right (not_not.mpr h2)
      have hempty : Finset.univ.filter (fun ρ : F => e1 + ρ * e2 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ρ _
        simp [h2, h1]
      rw [hempty]
      simp
    · have hsub : Finset.univ.filter (fun ρ : F => e1 + ρ * e2 = 0) ⊆ {-e1 / e2} := by
        intro ρ hρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hρ ⊢
        rw [eq_div_iff h2]
        linear_combination hρ
      exact le_trans (Finset.card_le_card hsub) (by simp)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/-- Local polynomial helpers for `γ`-batching soundness. -/
private lemma eval_sum_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (x : F) :
    (∑ i ∈ s, p i).eval x = ∑ i ∈ s, (p i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, eval_add, ih]

private lemma coeff_sum_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (k : ℕ) :
    (∑ i ∈ s, p i).coeff k = ∑ i ∈ s, (p i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, coeff_add, ih]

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

/-- **HyperNova `γ`-Batching Exact Soundness (`≤ t / |F|` in `ℚ`)**:
    if ANY of the `t + 1` batched terms (the `t` LCCS evaluations `e_0, ..., e_{t-1}` or the
    CCS term `e_t`) has nonzero error, at most `t` challenges `γ ∈ F` cause
    `∑_{j : Fin (t + 1)} γ^j * e j = 0`, bounding false acceptance by `t / |F|`. -/
theorem hypernova_gamma_batch_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {t : ℕ} (e : Fin (t + 1) → F) (j0 : Fin (t + 1)) (hbad : e j0 ≠ 0) :
    ((Finset.univ.filter (fun γ : F => ∑ j : Fin (t + 1), γ ^ j.val * e j = 0)).card : ℚ) /
      (Fintype.card F : ℚ) ≤ (t : ℚ) / (Fintype.card F : ℚ) := by
  let P : Polynomial F := ∑ j : Fin (t + 1), C (e j) * X ^ j.val
  have hPne : P ≠ 0 := by
    intro h0
    have hc : P.coeff j0.val = e j0 := by
      dsimp only [P]
      rw [coeff_sum_local, Finset.sum_eq_single j0]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro j _ hne
        have hval : j.val ≠ j0.val := fun h => hne (Fin.ext h)
        simp [coeff_C_mul, coeff_X_pow, hval.symm]
      · intro hnm; exact absurd (Finset.mem_univ j0) hnm
    rw [h0, coeff_zero] at hc
    exact hbad hc.symm
  have hdeg : P.natDegree ≤ t := by
    dsimp only [P]
    apply natDegree_sum_le_of_forall
    intro j _
    exact le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_X_pow_le j.val) (by omega))
  have hsub : Finset.univ.filter (fun γ : F => ∑ j : Fin (t + 1), γ ^ j.val * e j = 0) ⊆
      P.roots.toFinset := by
    intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot]
    dsimp only [P]
    rw [eval_sum_local]
    have hrew : ∑ j : Fin (t + 1), (C (e j) * X ^ j.val).eval γ =
        ∑ j : Fin (t + 1), γ ^ j.val * e j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
    rw [hrew]
    exact hγ
  have hcard : (Finset.univ.filter (fun γ : F => ∑ j : Fin (t + 1), γ ^ j.val * e j = 0)).card ≤ t :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

/-! ## Section 3: ProtoGalaxy (2023) k-to-1 Lagrange Witness Folding Interpolation -/

/-- Lagrange basis polynomial `L_i(X)` for distinct domain points `ω : Fin k → F`. -/
noncomputable def pgLagrange {F : Type*} [Field F] {k : ℕ}
    (ω : Fin k → F) (i : Fin k) : Polynomial F :=
  ∏ j ∈ Finset.univ.erase i, (C ((ω i - ω j)⁻¹) * (X - C (ω j)))

/-- Exact Kronecker delta of `pgLagrange` on distinct domain points `ω`. -/
theorem pgLagrange_eval {F : Type*} [Field F] {k : ℕ}
    (ω : Fin k → F) (hinj : Function.Injective ω) (i j : Fin k) :
    (pgLagrange ω i).eval (ω j) = if j = i then 1 else 0 := by
  unfold pgLagrange
  have heval_prod : ∀ (s : Finset (Fin k)) (p : Fin k → Polynomial F) (x : F),
      (∏ a ∈ s, p a).eval x = ∏ a ∈ s, (p a).eval x := by
    intro s p x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih => rw [Finset.prod_insert has, Finset.prod_insert has, eval_mul, ih]
  rw [heval_prod]
  by_cases hij : j = i
  · subst hij
    simp only [↓reduceIte]
    apply Finset.prod_eq_one
    intro r hr
    have hne : r ≠ j := (Finset.mem_erase.mp hr).1
    have hsub : ω j - ω r ≠ 0 := sub_ne_zero.mpr (fun h => hne (hinj h).symm)
    simp [inv_mul_cancel₀ hsub]
  · simp only [hij, ↓reduceIte]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
    apply Finset.prod_eq_zero hjmem
    simp

/-- **ProtoGalaxy `k`-to-`1` Folded Witness Exact Recovery**:
    evaluating the degree-`(k - 1)` folded witness curve `Z(X) = ∑_{i : Fin k} L_i(X) * z_i`
    at each domain point `ω j` recovers the exact `j`-th instance witness `z j`. -/
theorem protogalaxy_witness_interp_exact {F : Type*} [Field F] {k : ℕ}
    (ω : Fin k → F) (hinj : Function.Injective ω) (z : Fin k → F) (j : Fin k) :
    (∑ i : Fin k, C (z i) * pgLagrange ω i).eval (ω j) = z j := by
  rw [eval_sum_local]
  have hterm : ∀ i : Fin k, (C (z i) * pgLagrange ω i).eval (ω j) = if i = j then z j else 0 := by
    intro i
    rw [eval_mul, eval_C, pgLagrange_eval ω hinj i j]
    by_cases h : i = j
    · subst h; simp
    · have hne : j ≠ i := fun heq => h heq.symm
      simp [h, hne]
  simp_rw [hterm]
  simp

end HyperNovaCCS
