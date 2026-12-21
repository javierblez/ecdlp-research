import Mathlib

/-!
# Spartan (CRYPTO 2020) R1CS-to-Sum-Check Reduction, Multilinear Schwartz-Zippel Soundness,
# and Spark Sparse-Matrix Multilinear Evaluation & Offline Memory-Checking

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Multilinear Extensions (MLE) over `{0, 1}^n`**:
   - Equality indicator polynomial `eqPoly` and Kronecker delta `eqPoly_bool_kronecker`.
   - Multilinear extension `mle`, hypercube agreement `mle_agrees_on_hypercube`, and linearity.
   - Recursive 1-variable folding identity `mle_cons_split`.
2. **Exact General `m`-Variable Multilinear Schwartz-Zippel Theorem**:
   - Exact root count bound `mle_zero_card_le` (`≤ m * |F|^(m - 1)` for nonzero `R` on `{0, 1}^m`,
     or cleanly `card * |F| ≤ m * |F|^m` avoiding `m - 1` subtraction edge cases!).
   - Exact soundness probability bound `mle_soundness_prob_le` (`≤ m / |F|` in `ℚ`).
3. **Spartan (CRYPTO 2020) Outer & Inner R1CS-to-Sum-Check Protocol**:
   - Outer sum-check completeness `spartan_outer_completeness` and exact `≤ m / |F|` soundness
     `spartan_outer_soundness_le`.
   - Inner sum-check bilinear matrix-vector folding `spartan_inner_sumcheck_identity`.
4. **Spark Sparse-Matrix Representation & Offline Memory-Checking (BEGKN / Setty 2020)**:
   - Exact dense-to-sparse MLE evaluation equivalence `spark_sparse_mle_exact` (`O(K)` vs `O(2^(2m))`).
   - Exact grand-product offline memory-checking step invariant `spark_memory_check_step` &
     multi-read telescope `spark_memory_check_chain`.
-/

namespace SpartanSpark

open scoped BigOperators

/-! ## Section 1: Multilinear Extensions (MLE) over {0, 1}^n -/

/-- Boolean hypercube embedding `{0, 1}^n → F^n`. -/
def boolVec {F : Type*} [Zero F] [One F] {n : ℕ} (b : Fin n → Bool) : Fin n → F :=
  fun i => if b i then 1 else 0

/-- Multilinear equality indicator `eq̃(r, x) = ∏ i, (r_i * x_i + (1 - r_i) * (1 - x_i))`. -/
def eqPoly {F : Type*} [CommRing F] {n : ℕ} (r x : Fin n → F) : F :=
  ∏ i : Fin n, (r i * x i + (1 - r i) * (1 - x i))

/-- On Boolean hypercube points, `eqPoly (boolVec b) (boolVec x)` is the exact Kronecker delta. -/
theorem eqPoly_bool_kronecker {F : Type*} [CommRing F] {n : ℕ}
    (b x : Fin n → Bool) :
    eqPoly (F := F) (boolVec b) (boolVec x) = if b = x then 1 else 0 := by
  unfold eqPoly boolVec
  by_cases h : b = x
  · subst h
    simp only [↓reduceIte]
    apply Finset.prod_eq_one
    intro i _
    cases b i <;> simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, b i ≠ x i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hbi : b i <;> cases hxi : x i <;> simp_all

/-- Multilinear extension `f̃(r) = ∑_{b ∈ {0, 1}^n} f(b) * eq̃(r, b)`. -/
def mle {F : Type*} [CommRing F] {n : ℕ} (f : (Fin n → Bool) → F) (r : Fin n → F) : F :=
  ∑ b : Fin n → Bool, f b * eqPoly r (boolVec b)

/-- `mle f` agrees identically with `f` on every hypercube vertex `x ∈ {0, 1}^n`. -/
theorem mle_agrees_on_hypercube {F : Type*} [CommRing F] {n : ℕ}
    (f : (Fin n → Bool) → F) (x : Fin n → Bool) :
    mle f (boolVec x) = f x := by
  unfold mle
  have hterm : ∀ b : Fin n → Bool,
      f b * eqPoly (boolVec x) (boolVec b) = if b = x then f x else 0 := by
    intro b
    rw [eqPoly_bool_kronecker]
    by_cases h : b = x
    · subst h; simp
    · have hne : x ≠ b := fun heq => h heq.symm
      simp [h, hne]
  simp_rw [hterm]
  simp

/-- Linearity of `mle`: `mle (f + g) r = mle f r + mle g r`. -/
theorem mle_add {F : Type*} [CommRing F] {n : ℕ}
    (f g : (Fin n → Bool) → F) (r : Fin n → F) :
    mle (fun b => f b + g b) r = mle f r + mle g r := by
  unfold mle
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- `mle` scalar-difference linearity: `mle (f - g) r = mle f r - mle g r`. -/
theorem mle_sub {F : Type*} [CommRing F] {n : ℕ}
    (f g : (Fin n → Bool) → F) (r : Fin n → F) :
    mle (fun b => f b - g b) r = mle f r - mle g r := by
  unfold mle
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- `eqPoly` splitting along the head coordinate `Fin.cons`. -/
lemma eqPoly_cons {F : Type*} [CommRing F] {n : ℕ}
    (t : F) (rest : Fin n → F) (b0 : Bool) (brest : Fin n → Bool) :
    eqPoly (Fin.cons t rest) (boolVec (Fin.cons b0 brest)) =
      (if b0 then t else 1 - t) * eqPoly rest (boolVec brest) := by
  unfold eqPoly
  rw [Fin.prod_univ_succ]
  congr 1
  unfold boolVec
  cases b0 <;> simp

/-- Splitting `mle` on `n + 1` variables into linear interpolation along the first coordinate:
    `f̃(t, rest) = (1 - t) * f₀̃(rest) + t * f₁̃(rest)`. -/
theorem mle_cons_split {F : Type*} [CommRing F] {n : ℕ}
    (f : (Fin (n + 1) → Bool) → F) (t : F) (rest : Fin n → F) :
    mle f (Fin.cons t rest) =
      (1 - t) * mle (fun b => f (Fin.cons false b)) rest +
      t * mle (fun b => f (Fin.cons true b)) rest := by
  unfold mle
  let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun v => (v 0, fun i => v i.succ)
      left_inv := fun ⟨b0, br⟩ => by
        ext
        · simp
        · simp
      right_inv := fun v => by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk]
  rw [add_comm]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro br _
    rw [eqPoly_cons]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro br _
    rw [eqPoly_cons]
    simp only [↓reduceIte]
    ring

/-! ## Section 2: Exact General m-Variable Multilinear Schwartz-Zippel Theorem -/

/-- **Exact Multilinear Schwartz-Zippel Root-Count Bound**:
    for ANY `m : ℕ` and ANY function `f : (Fin m → Bool) → F` that is nonzero at some vertex `x0`,
    `|{r ∈ F^m : f̃(r) = 0}| * |F| ≤ m * |F|^m` (equivalently `≤ m * |F|^(m - 1)` for `m ≥ 1`
    and `0` for `m = 0`). -/
theorem mle_zero_card_mul_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ (m : ℕ) (f : (Fin m → Bool) → F) (x0 : Fin m → Bool), f x0 ≠ 0 →
      (Finset.univ.filter (fun r : Fin m → F => mle f r = 0)).card * Fintype.card F ≤
        m * Fintype.card F ^ m := by
  intro m
  induction m with
  | zero =>
    intro f x0 hx0
    have hempty : Finset.univ.filter (fun r : Fin 0 → F => mle f r = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _
      have hr : r = boolVec x0 := funext (fun i => Fin.elim0 i)
      rw [hr, mle_agrees_on_hypercube]
      exact hx0
    rw [hempty]
    simp
  | succ m ih =>
    intro f x0 hx0
    let f0 : (Fin m → Bool) → F := fun b => f (Fin.cons false b)
    let f1 : (Fin m → Bool) → F := fun b => f (Fin.cons true b)
    let diff : (Fin m → Bool) → F := fun b => f1 b - f0 b
    let eF : (F × (Fin m → F)) ≃ (Fin (m + 1) → F) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun v => (v 0, fun i => v i.succ)
        left_inv := fun ⟨a, br⟩ => by ext <;> simp
        right_inv := fun v => by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have hcard_eq :
        (Finset.univ.filter (fun r : Fin (m + 1) → F => mle f r = 0)).card =
        ∑ rest : Fin m → F,
          (Finset.univ.filter (fun t : F => mle f (Fin.cons t rest) = 0)).card := by
      have h1 : (Finset.univ.filter (fun r : Fin (m + 1) → F => mle f r = 0)).card =
          (Finset.univ.filter (fun p : F × (Fin m → F) => mle f (Fin.cons p.1 p.2) = 0)).card := by
        refine Finset.card_bij (fun r _ => eF.symm r) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          have : Fin.cons (eF.symm r).1 (eF.symm r).2 = r := eF.apply_symm_apply r
          rw [this]
          exact hr
        · intro a _ b _ hab; exact eF.symm.injective hab
        · intro p hp
          refine ⟨eF p, ?_, eF.symm_apply_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      rw [h1]
      have h2 : (Finset.univ.filter (fun p : F × (Fin m → F) => mle f (Fin.cons p.1 p.2) = 0)).card =
          ∑ rest : Fin m → F,
            (Finset.univ.filter (fun t : F => mle f (Fin.cons t rest) = 0)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl
        intro rest _
        rw [Finset.card_filter]
      exact h2
    rw [hcard_eq]
    by_cases hdiff : ∃ b : Fin m → Bool, diff b ≠ 0
    · rcases hdiff with ⟨b0, hb0⟩
      have hbad := ih diff b0 hb0
      have hrow : ∀ rest : Fin m → F,
          (Finset.univ.filter (fun t : F => mle f (Fin.cons t rest) = 0)).card ≤
            if mle diff rest = 0 then Fintype.card F else 1 := by
        intro rest
        by_cases hd : mle diff rest = 0
        · simp only [hd, ↓reduceIte]
          exact Finset.card_le_univ _
        · simp only [hd, ↓reduceIte]
          have hlin : ∀ t : F, mle f (Fin.cons t rest) = 0 ↔
              t = -mle f0 rest / mle diff rest := by
            intro t
            rw [mle_cons_split]
            have hsub : mle diff rest = mle f1 rest - mle f0 rest := mle_sub f1 f0 rest
            constructor
            · intro hz
              rw [eq_div_iff hd]
              rw [hsub]
              linear_combination hz
            · intro ht
              have hmul := (eq_div_iff hd).mp ht
              rw [hsub] at hmul
              linear_combination hmul
          have hsub_sing : Finset.univ.filter (fun t : F => mle f (Fin.cons t rest) = 0) ⊆
              {-mle f0 rest / mle diff rest} := by
            intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at ht ⊢
            exact (hlin t).mp ht
          exact le_trans (Finset.card_le_card hsub_sing) (by simp)
      have hsum_le :
          ∑ rest : Fin m → F,
            (Finset.univ.filter (fun t : F => mle f (Fin.cons t rest) = 0)).card ≤
          (Finset.univ.filter (fun rest : Fin m → F => mle diff rest = 0)).card * Fintype.card F +
            Fintype.card F ^ m := by
        calc ∑ rest : Fin m → F,
              (Finset.univ.filter (fun t : F => mle f (Fin.cons t rest) = 0)).card
            ≤ ∑ rest : Fin m → F, (if mle diff rest = 0 then Fintype.card F else 1) :=
                Finset.sum_le_sum (fun rest _ => hrow rest)
          _ ≤ ∑ rest : Fin m → F, ((if mle diff rest = 0 then Fintype.card F else 0) + 1) := by
                apply Finset.sum_le_sum
                intro rest _
                split_ifs <;> omega
          _ = (∑ rest : Fin m → F, if mle diff rest = 0 then Fintype.card F else 0) +
                ∑ _rest : Fin m → F, 1 := Finset.sum_add_distrib
          _ = (Finset.univ.filter (fun rest : Fin m → F => mle diff rest = 0)).card * Fintype.card F +
                Fintype.card F ^ m := by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
                simp [Fintype.card_fin]
      calc (∑ rest : Fin m → F,
              (Finset.univ.filter (fun t : F => mle f (Fin.cons t rest) = 0)).card) * Fintype.card F
          ≤ ((Finset.univ.filter (fun rest : Fin m → F => mle diff rest = 0)).card * Fintype.card F +
              Fintype.card F ^ m) * Fintype.card F := Nat.mul_le_mul_right _ hsum_le
        _ ≤ (m * Fintype.card F ^ m + Fintype.card F ^ m) * Fintype.card F :=
              Nat.mul_le_mul_right _ (Nat.add_le_add_right hbad _)
        _ = (m + 1) * Fintype.card F ^ (m + 1) := by ring
    · push Not at hdiff
      have hsame : ∀ b : Fin m → Bool, f1 b = f0 b := fun b => sub_eq_zero.mp (hdiff b)
      have hx0_rest : f0 (fun i => x0 i.succ) ≠ 0 := by
        have hcons : Fin.cons (x0 0) (fun i => x0 i.succ) = x0 := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp
        cases hx00 : x0 0
        · rw [hx00] at hcons
          change f (Fin.cons false (fun i => x0 i.succ)) ≠ 0
          rw [hcons]; exact hx0
        · change f0 (fun i => x0 i.succ) ≠ 0
          rw [← hsame]
          change f (Fin.cons true (fun i => x0 i.succ)) ≠ 0
          rw [hx00] at hcons
          rw [hcons]; exact hx0
      have hbad0 := ih f0 (fun i => x0 i.succ) hx0_rest
      have hconst : ∀ (t : F) (rest : Fin m → F),
          mle f (Fin.cons t rest) = mle f0 rest := by
        intro t rest
        rw [mle_cons_split]
        have hf10 : mle f1 rest = mle f0 rest := by
          unfold mle
          apply Finset.sum_congr rfl
          intro b _
          rw [hsame b]
        change (1 - t) * mle f0 rest + t * mle f1 rest = mle f0 rest
        rw [hf10]
        ring
      have hsum_eq :
          ∑ rest : Fin m → F,
            (Finset.univ.filter (fun t : F => mle f (Fin.cons t rest) = 0)).card =
          (Finset.univ.filter (fun rest : Fin m → F => mle f0 rest = 0)).card * Fintype.card F := by
        simp_rw [hconst]
        have hterm : ∀ rest : Fin m → F,
            (Finset.univ.filter (fun _t : F => mle f0 rest = 0)).card =
              if mle f0 rest = 0 then Fintype.card F else 0 := by
          intro rest
          by_cases h : mle f0 rest = 0 <;> simp [h]
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [hsum_eq]
      calc (Finset.univ.filter (fun rest : Fin m → F => mle f0 rest = 0)).card * Fintype.card F *
            Fintype.card F
          ≤ (m * Fintype.card F ^ m) * Fintype.card F := Nat.mul_le_mul_right _ hbad0
        _ ≤ ((m + 1) * Fintype.card F ^ m) * Fintype.card F :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ m))
        _ = (m + 1) * Fintype.card F ^ (m + 1) := by ring

/-- **Exact Multilinear Schwartz-Zippel Probability Bound (`≤ m / |F|` in `ℚ`)**:
    for any nonzero hypercube function `f : (Fin m → Bool) → F`, the fraction of random points
    `r ∈ F^m` where `f̃(r) = 0` is at most `m / |F|`. -/
theorem mle_soundness_prob_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (f : (Fin m → Bool) → F) (x0 : Fin m → Bool) (hx0 : f x0 ≠ 0) :
    ((Finset.univ.filter (fun r : Fin m → F => mle f r = 0)).card : ℚ) /
      ((Fintype.card F : ℚ) ^ m) ≤ (m : ℚ) / (Fintype.card F : ℚ) := by
  have hFpos : (0 : ℚ) < (Fintype.card F : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpowpos : (0 : ℚ) < (Fintype.card F : ℚ) ^ m := pow_pos hFpos m
  rw [div_le_div_iff₀ hpowpos hFpos]
  have hnat := mle_zero_card_mul_le m f x0 hx0
  have hq : ((Finset.univ.filter (fun r : Fin m → F => mle f r = 0)).card : ℚ) * (Fintype.card F : ℚ) ≤
      (m : ℚ) * (Fintype.card F : ℚ) ^ m := by
    exact_mod_cast hnat
  exact hq

/-! ## Section 3: Spartan (CRYPTO 2020) Outer & Inner R1CS-to-Sum-Check Protocol -/

/-- R1CS matrix-vector product `(M · z)_x = ∑_{y ∈ {0,1}^n} M(x, y) * z(y)`. -/
def matVec {F : Type*} [CommRing F] {m n : ℕ}
    (M : (Fin m → Bool) → (Fin n → Bool) → F) (z : (Fin n → Bool) → F)
    (x : Fin m → Bool) : F :=
  ∑ y : Fin n → Bool, M x y * z y

/-- R1CS residual at constraint row `x`: `R(x) = (Az)_x * (Bz)_x - (Cz)_x`. -/
def r1csResidual {F : Type*} [CommRing F] {m n : ℕ}
    (A B C : (Fin m → Bool) → (Fin n → Bool) → F) (z : (Fin n → Bool) → F)
    (x : Fin m → Bool) : F :=
  matVec A z x * matVec B z x - matVec C z x

/-- Spartan outer sum-check sum `G(τ) = ∑_{x ∈ {0,1}^m} eq̃(τ, x) * ((Az)_x * (Bz)_x - (Cz)_x)`. -/
def spartanOuterSum {F : Type*} [CommRing F] {m n : ℕ}
    (A B C : (Fin m → Bool) → (Fin n → Bool) → F) (z : (Fin n → Bool) → F)
    (τ : Fin m → F) : F :=
  ∑ x : Fin m → Bool, eqPoly τ (boolVec x) * r1csResidual A B C z x

/-- Spartan outer sum-check equals the MLE of the R1CS residual evaluated at `τ`. -/
theorem spartan_outer_eq_mle {F : Type*} [CommRing F] {m n : ℕ}
    (A B C : (Fin m → Bool) → (Fin n → Bool) → F) (z : (Fin n → Bool) → F)
    (τ : Fin m → F) :
    spartanOuterSum A B C z τ = mle (r1csResidual A B C z) τ := by
  unfold spartanOuterSum mle
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- **Spartan Outer Sum-Check Completeness**:
    if witness `z` satisfies every R1CS constraint `(Az)_x * (Bz)_x = (Cz)_x`, then
    `spartanOuterSum A B C z τ = 0` for EVERY challenge `τ ∈ F^m`. -/
theorem spartan_outer_completeness {F : Type*} [CommRing F] {m n : ℕ}
    (A B C : (Fin m → Bool) → (Fin n → Bool) → F) (z : (Fin n → Bool) → F)
    (hsat : ∀ x : Fin m → Bool, matVec A z x * matVec B z x = matVec C z x)
    (τ : Fin m → F) :
    spartanOuterSum A B C z τ = 0 := by
  unfold spartanOuterSum r1csResidual
  apply Finset.sum_eq_zero
  intro x _
  rw [hsat x, sub_self, mul_zero]

/-- **Spartan Outer Sum-Check Exact Soundness (`≤ m / |F|` in `ℚ`)**:
    if ANY R1CS row `x0` is violated (`(Az)_{x0} * (Bz)_{x0} ≠ (Cz)_{x0}`), then at most a
    `m / |F|` fraction of random challenges `τ ∈ F^m` cause `spartanOuterSum A B C z τ = 0`. -/
theorem spartan_outer_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (A B C : (Fin m → Bool) → (Fin n → Bool) → F) (z : (Fin n → Bool) → F)
    (x0 : Fin m → Bool) (hviol : matVec A z x0 * matVec B z x0 ≠ matVec C z x0) :
    ((Finset.univ.filter (fun τ : Fin m → F => spartanOuterSum A B C z τ = 0)).card : ℚ) /
      ((Fintype.card F : ℚ) ^ m) ≤ (m : ℚ) / (Fintype.card F : ℚ) := by
  have hres : r1csResidual A B C z x0 ≠ 0 := sub_ne_zero.mpr hviol
  have hfilt : Finset.univ.filter (fun τ : Fin m → F => spartanOuterSum A B C z τ = 0) =
      Finset.univ.filter (fun τ : Fin m → F => mle (r1csResidual A B C z) τ = 0) := by
    ext τ
    simp [spartan_outer_eq_mle]
  rw [hfilt]
  exact mle_soundness_prob_le (r1csResidual A B C z) x0 hres

/-- Bivariate multilinear extension of an R1CS matrix `M(x, y)` evaluated at `(rx, ry)`. -/
def matMLE {F : Type*} [CommRing F] {m n : ℕ}
    (M : (Fin m → Bool) → (Fin n → Bool) → F) (rx : Fin m → F) (ry : Fin n → F) : F :=
  ∑ x : Fin m → Bool, ∑ y : Fin n → Bool,
    M x y * eqPoly rx (boolVec x) * eqPoly ry (boolVec y)

/-- **Spartan Inner Sum-Check Bilinear Folding Identity**:
    evaluating the MLE of `(M · z)` at `rx` equals the inner sum-check over `y ∈ {0, 1}^n`:
    `mle (matVec M z) rx = ∑ y, matMLE M rx (boolVec y) * z y`. -/
theorem spartan_inner_sumcheck_identity {F : Type*} [CommRing F] {m n : ℕ}
    (M : (Fin m → Bool) → (Fin n → Bool) → F) (z : (Fin n → Bool) → F) (rx : Fin m → F) :
    mle (matVec M z) rx = ∑ y : Fin n → Bool, matMLE M rx (boolVec y) * z y := by
  have hmat : ∀ y : Fin n → Bool,
      matMLE M rx (boolVec y) = ∑ x : Fin m → Bool, M x y * eqPoly rx (boolVec x) := by
    intro y
    unfold matMLE
    apply Finset.sum_congr rfl
    intro x _
    have hinner : ∀ y' : Fin n → Bool,
        M x y' * eqPoly rx (boolVec x) * eqPoly (boolVec y) (boolVec y') =
          if y' = y then M x y * eqPoly rx (boolVec x) else 0 := by
      intro y'
      rw [eqPoly_bool_kronecker]
      by_cases h : y' = y
      · subst h; simp
      · have hne : y ≠ y' := fun heq => h heq.symm
        simp [h, hne]
    simp_rw [hinner]
    simp
  simp_rw [hmat, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold mle matVec
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-! ## Section 4: Spark Sparse-Matrix MLE & Offline Memory-Checking (Setty 2020) -/

/-- Dense matrix reconstructed from a `K`-entry sparse table `(row_k, col_k, val_k)`. -/
def sparseToDense {F : Type*} [CommRing F] {m n K : ℕ}
    (row : Fin K → Fin m → Bool) (col : Fin K → Fin n → Bool) (val : Fin K → F)
    (x : Fin m → Bool) (y : Fin n → Bool) : F :=
  ∑ k : Fin K, if row k = x ∧ col k = y then val k else 0

/-- **Spark Sparse-Matrix `O(K)` Evaluation Exactness**:
    evaluating the bivariate MLE `matMLE` of a sparse matrix with `K` nonzero entries equals the
    `K`-term sparse sum `∑ k, val_k * eq̃(rx, row_k) * eq̃(ry, col_k)`, reducing prover work from
    `O(2^(m+n))` to `O(K)`. -/
theorem spark_sparse_mle_exact {F : Type*} [CommRing F] {m n K : ℕ}
    (row : Fin K → Fin m → Bool) (col : Fin K → Fin n → Bool) (val : Fin K → F)
    (rx : Fin m → F) (ry : Fin n → F) :
    matMLE (sparseToDense row col val) rx ry =
      ∑ k : Fin K, val k * eqPoly rx (boolVec (row k)) * eqPoly ry (boolVec (col k)) := by
  unfold matMLE sparseToDense
  have h1 : ∀ x : Fin m → Bool, ∀ y : Fin n → Bool,
      (∑ k : Fin K, if row k = x ∧ col k = y then val k else 0) *
        eqPoly rx (boolVec x) * eqPoly ry (boolVec y) =
      ∑ k : Fin K, if row k = x ∧ col k = y then
        val k * eqPoly rx (boolVec x) * eqPoly ry (boolVec y) else 0 := by
    intro x y
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  simp_rw [h1]
  trans (∑ x : Fin m → Bool, ∑ k : Fin K, ∑ y : Fin n → Bool,
      if row k = x ∧ col k = y then
        val k * eqPoly rx (boolVec x) * eqPoly ry (boolVec y) else 0)
  · apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_comm
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    have hinner : ∀ x : Fin m → Bool,
        (∑ y : Fin n → Bool, if row k = x ∧ col k = y then
          val k * eqPoly rx (boolVec x) * eqPoly ry (boolVec y) else 0) =
        if x = row k then val k * eqPoly rx (boolVec (row k)) * eqPoly ry (boolVec (col k)) else 0 := by
      intro x
      by_cases hx : x = row k
      · subst hx
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (col k)]
        · simp
        · intro y _ hne
          have hne' : col k ≠ y := fun h => hne h.symm
          simp [hne']
        · intro hnm; exact absurd (Finset.mem_univ _) hnm
      · have hne : row k ≠ x := fun h => hx h.symm
        simp [hx, hne]
    simp_rw [hinner]
    simp

/-- Offline memory-checking Reed-Solomon multiset fingerprint `h(a, v, t) = a + γ*v + γ^2*t - α`. -/
def memHash {F : Type*} [CommRing F] (γ α a v t : F) : F :=
  a + γ * v + γ ^ 2 * t - α

/-- **Spark / BEGKN Offline Memory-Checking Single-Read Grand-Product Invariant**:
    reading `(a, v, t_old)` from memory (where the current state at address `a` holds `(v, t_old)`)
    and writing back `(a, v, t_new)` updates `WS` while preserving the exact multiset grand-product
    relation `WS_init * (∏ writes) = (∏ reads) * WS_final`. -/
theorem spark_memory_check_step {F : Type*} [CommRing F]
    (γ α : F) (WS_init W_prod R_prod WS_other a v t_old t_new : F)
    (hinv : WS_init * W_prod = R_prod * (WS_other * memHash γ α a v t_old)) :
    WS_init * (W_prod * memHash γ α a v t_new) =
      (R_prod * memHash γ α a v t_old) * (WS_other * memHash γ α a v t_new) := by
  calc WS_init * (W_prod * memHash γ α a v t_new)
      = (WS_init * W_prod) * memHash γ α a v t_new := by ring
    _ = (R_prod * (WS_other * memHash γ α a v t_old)) * memHash γ α a v t_new := by rw [hinv]
    _ = (R_prod * memHash γ α a v t_old) * (WS_other * memHash γ α a v t_new) := by ring

/-- **Spark / BEGKN Multi-Read Timestamp Chain Telescope**:
    if a single memory cell `(a, v)` is initialized with timestamp `ts 0` and read `L` times at
    consecutive timestamps `ts 0, ts 1, ..., ts L`, then
    `h(a, v, ts 0) * ∏_{i < L} h(a, v, ts (i + 1)) = (∏_{i < L} h(a, v, ts i)) * h(a, v, ts L)`. -/
theorem spark_memory_check_chain {F : Type*} [CommRing F]
    (γ α a v : F) (ts : ℕ → F) :
    ∀ L : ℕ,
      memHash γ α a v (ts 0) * (∏ i ∈ Finset.range L, memHash γ α a v (ts (i + 1))) =
        (∏ i ∈ Finset.range L, memHash γ α a v (ts i)) * memHash γ α a v (ts L) := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc memHash γ α a v (ts 0) *
          ((∏ i ∈ Finset.range L, memHash γ α a v (ts (i + 1))) * memHash γ α a v (ts (L + 1)))
        = (memHash γ α a v (ts 0) * ∏ i ∈ Finset.range L, memHash γ α a v (ts (i + 1))) *
            memHash γ α a v (ts (L + 1)) := by ring
      _ = ((∏ i ∈ Finset.range L, memHash γ α a v (ts i)) * memHash γ α a v (ts L)) *
            memHash γ α a v (ts (L + 1)) := by rw [ih]

end SpartanSpark
