import Mathlib

/-!
# LFKN (JACM 1992) Multivariate Sum-Check, HyperPlonk ZeroCheck, &
# Elliptic-Curve Multilinear Polynomial Commitment Binding

Standalone Lean 4 + Mathlib formalization of interactive multivariate polynomial protocols
and their elliptic-curve commitment binding:

1. **Boolean Hypercube & Multilinear Extensions (`mle`)**:
   - Equality polynomial `eqPoly b x = ∏ i, if b i then x i else 1 - x i`.
   - Exact Kronecker delta on `{0, 1}^n`: `eqPoly b (boolToField c) = if b = c then 1 else 0`.
   - Multilinear extension `mle f x = ∑ b, f b * eqPoly b x`: exact hypercube agreement
     `mle f (boolToField c) = f c`, linearity, uniqueness, and exact 1-variable folding
     `mle f (Fin.cons a rest) = (1 - a) * mle (f ∘ Fin.cons false) rest + a * mle (f ∘ Fin.cons true) rest`.
2. **Exact Multilinear Schwartz-Zippel Lemma (`≤ n / |F|` in `ℚ`)**:
   - Full inductive proof on `n`: for ANY nonzero `f : (Fin n → Bool) → F` over a finite field `F`,
     `|{x : Fin n → F | mle f x = 0}| ≤ n * |F|^{n - 1}`, giving exact zero probability `≤ n / |F|` in `ℚ`.
3. **HyperPlonk `ZeroCheck` Reduction (Chen-Bünz-Boneh-Zhang, EUROCRYPT 2023)**:
   - Completeness: `∀ b, f b = 0 → ∀ α, ∑ b, f b * eqPoly b α = 0`.
   - Soundness: if `∃ b, f b ≠ 0`, `Pr_α[∑ b, f b * eqPoly b α = 0] ≤ n / |F|` in `ℚ`.
4. **Full Inductive LFKN (JACM 1992) `n`-Round Multivariate Sum-Check Soundness (`≤ n * d / |F|`)**:
   - Formalizes an arbitrary `n`-round interactive prover (tree of degree-`≤ d` univariate polynomials
     `prover k (r_0, ..., r_{k-1}) : Polynomial F`) against an arbitrary multivariate polynomial
     oracle `P : (Fin n → F) → F` with honest partial-sum polynomials `truePoly` of degree `≤ d`.
   - Exact completeness: honest prover passes all `n` round sum checks and final evaluation check
     for EVERY challenge vector `r : Fin n → F`.
   - **Full inductive soundness theorem (`sumcheck_soundness_card_le`)**: for ANY cheating prover
     claiming `H ≠ trueSum`, the number of accepting challenge vectors `r : Fin n → F` is
     strictly **`≤ n * d * |F|^{n - 1}`**, yielding exact soundness probability **`≤ (n * d) / |F|`** in `ℚ`!
5. **Elliptic-Curve Multilinear Polynomial Commitment Binding**:
   - Over a prime-order EC group `G` (`r` prime), `mleCommit Gs f = ∑ b, [f b](Gs b)` is
     additively and scalarly homomorphic; any binding collision `mleCommit Gs f1 = mleCommit Gs f2`
     with `f1 ≠ f2` constructively yields a nontrivial discrete-log relation `∑ b, [f1 b - f2 b](Gs b) = 0`,
     and extracts the trapdoor discrete log on 2-basis commitments.

Zero `sorry`, zero custom axioms, strictly core axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MultivariateSumcheck

/-! ## Section 1: Boolean Hypercube & Multilinear Extensions (`mle`) -/

/-- Embed boolean vector `b : Fin n → Bool` into `{0, 1}^n ⊆ F^n`. -/
def boolToField {F : Type*} [Ring F] {n : ℕ} (b : Fin n → Bool) : Fin n → F :=
  fun i => if b i then 1 else 0

/-- Multilinear Lagrange basis / equality polynomial `eqPoly b x = ∏ i, (if b i then x i else 1 - x i)`. -/
def eqPoly {F : Type*} [CommRing F] {n : ℕ} (b : Fin n → Bool) (x : Fin n → F) : F :=
  ∏ i : Fin n, if b i then x i else 1 - x i

/-- Exact Kronecker delta on `{0, 1}^n`: `eqPoly b (boolToField c) = if b = c then 1 else 0`. -/
theorem eqPoly_bool_delta {F : Type*} [CommRing F] {n : ℕ} (b c : Fin n → Bool) :
    eqPoly b (boolToField (F := F) c) = if b = c then 1 else 0 := by
  unfold eqPoly boolToField
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte]
    apply Finset.prod_eq_one
    intro i _
    cases h : b i <;> simp
  · simp only [hbc, ↓reduceIte]
    have hex : ∃ i : Fin n, b i ≠ c i := by
      by_contra hall
      apply hbc
      funext i
      by_contra hne
      exact hall ⟨i, hne⟩
    rcases hex with ⟨i0, hi0⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i0)
    cases hb : b i0 <;> cases hc : c i0 <;> simp_all

/-- Multilinear extension `mle f x = ∑ b ∈ {0,1}^n, f(b) * eqPoly b x`. -/
def mle {F : Type*} [CommRing F] {n : ℕ} (f : (Fin n → Bool) → F) (x : Fin n → F) : F :=
  ∑ b : Fin n → Bool, f b * eqPoly b x

/-- **MLE Hypercube Agreement**: `mle f` agrees identically with `f` on `{0, 1}^n`. -/
theorem mle_agrees_on_hypercube {F : Type*} [CommRing F] {n : ℕ}
    (f : (Fin n → Bool) → F) (c : Fin n → Bool) :
    mle f (boolToField c) = f c := by
  unfold mle
  simp_rw [eqPoly_bool_delta]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hbc
    simp [hbc]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- **MLE Hypercube Uniqueness**: if two MLEs agree everywhere on `F^n`, their tables are identical. -/
theorem mle_injective {F : Type*} [CommRing F] {n : ℕ}
    {f g : (Fin n → Bool) → F} (h : mle f = mle g) : f = g := by
  funext c
  have := congrFun h (boolToField c)
  rwa [mle_agrees_on_hypercube, mle_agrees_on_hypercube] at this

/-- **MLE Linearity**: `mle` is `F`-linear in the hypercube table `f`. -/
theorem mle_linear {F : Type*} [CommRing F] {n : ℕ}
    (a : F) (f g : (Fin n → Bool) → F) (x : Fin n → F) :
    mle (fun b => a * f b + g b) x = a * mle f x + mle g x := by
  unfold mle
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Exact 1-Variable Multilinear Folding Identity**:
    `mle f (Fin.cons a rest) = (1 - a) * mle (f ∘ Fin.cons false) rest + a * mle (f ∘ Fin.cons true) rest`. -/
theorem mle_cons_fold {F : Type*} [CommRing F] {n : ℕ}
    (f : (Fin (n + 1) → Bool) → F) (a : F) (rest : Fin n → F) :
    mle f (Fin.cons a rest) =
      (1 - a) * mle (fun b => f (Fin.cons false b)) rest +
      a * mle (fun b => f (Fin.cons true b)) rest := by
  unfold mle eqPoly
  let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun v => (v 0, Fin.tail v)
      left_inv := fun p => Prod.ext (by simp) (by funext i; simp [Fin.tail])
      right_inv := fun v => by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp [Fin.tail] }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue : ∀ b : Fin n → Bool,
      f (Fin.cons true b) * ∏ i : Fin (n + 1), (if (Fin.cons true b : Fin (n + 1) → Bool) i then (Fin.cons a rest : Fin (n + 1) → F) i else 1 - (Fin.cons a rest : Fin (n + 1) → F) i) =
      a * (f (Fin.cons true b) * ∏ i : Fin n, (if b i then rest i else 1 - rest i)) := by
    intro b
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, ↓reduceIte, Fin.cons_succ]
    ring
  have hfalse : ∀ b : Fin n → Bool,
      f (Fin.cons false b) * ∏ i : Fin (n + 1), (if (Fin.cons false b : Fin (n + 1) → Bool) i then (Fin.cons a rest : Fin (n + 1) → F) i else 1 - (Fin.cons a rest : Fin (n + 1) → F) i) =
      (1 - a) * (f (Fin.cons false b) * ∏ i : Fin n, (if b i then rest i else 1 - rest i)) := by
    intro b
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.cons_succ]
    ring
  dsimp only [e, Equiv.coe_fn_mk]
  simp_rw [htrue, hfalse, ← Finset.mul_sum]
  ring

/-! ## Section 2: Exact Inductive Multilinear Schwartz-Zippel & HyperPlonk ZeroCheck -/

/-- **Full Inductive Multilinear Schwartz-Zippel Counting Bound**:
    over ANY finite field `F`, for ANY nonzero hypercube table `f : (Fin n → Bool) → F`
    (`∃ b, f b ≠ 0`), at most `n * |F| ^ (n - 1)` evaluation points `x : Fin n → F` satisfy
    `mle f x = 0`. -/
theorem multilinear_schwartz_zippel_card {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ {n : ℕ} (f : (Fin n → Bool) → F), (∃ b, f b ≠ 0) →
      (Finset.univ.filter (fun x : Fin n → F => mle f x = 0)).card ≤
        n * (Fintype.card F) ^ (n - 1) := by
  intro n
  induction n with
  | zero =>
    intro f ⟨b, hb⟩
    have hzero : Finset.univ.filter (fun x : Fin 0 → F => mle f x = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      have hx : x = boolToField b := by funext i; exact Fin.elim0 i
      rw [hx, mle_agrees_on_hypercube]
      exact hb
    rw [hzero, Finset.card_empty]
    simp
  | succ m ih =>
    intro f ⟨b0, hb0⟩
    let f0 : (Fin m → Bool) → F := fun b => f (Fin.cons false b)
    let f1 : (Fin m → Bool) → F := fun b => f (Fin.cons true b)
    let diff : (Fin m → Bool) → F := fun b => f1 b - f0 b
    let S := Finset.univ.filter (fun x : Fin (m + 1) → F => mle f x = 0)
    -- Reindex Fin (m+1) → F via F × (Fin m → F)
    let e : (F × (Fin m → F)) ≃ (Fin (m + 1) → F) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, Fin.tail x)
        left_inv := fun p => Prod.ext (by simp) (by funext i; simp [Fin.tail])
        right_inv := fun x => by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp [Fin.tail] }
    have hScard : S.card = ∑ rest : Fin m → F,
        (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card := by
      have h1 : S.card = (Finset.univ.filter (fun p : F × (Fin m → F) =>
          mle f (Fin.cons p.1 p.2) = 0)).card := by
        refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
        · intro x hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have he : Fin.cons (e.symm x).1 (e.symm x).2 = x := e.apply_symm_apply x
          rwa [he]
        · intro x1 _ x2 _ h; exact e.symm.injective h
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨e p, ?_, e.symm_apply_apply p⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hp
      rw [h1]
      have h2 : (Finset.univ.filter (fun p : F × (Fin m → F) => mle f (Fin.cons p.1 p.2) = 0)).card =
          ∑ rest : Fin m → F,
            (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        congr 1
        funext rest
        rw [Finset.card_filter]
      exact h2
    rw [hScard]
    -- Split cases on whether diff = f1 - f0 is identically zero or nonzero!
    by_cases hdiff : ∃ b, diff b ≠ 0
    · -- Case 1: diff ≠ 0. For bad rest where mle diff rest = 0 (at most m * |F|^{m-1} of them),
      -- at most |F| values of a work; for good rest where mle diff rest ≠ 0, AT MOST 1 value of a works!
      let Bad := Finset.univ.filter (fun rest : Fin m → F => mle diff rest = 0)
      have hBad_card : Bad.card ≤ m * (Fintype.card F) ^ (m - 1) := ih diff hdiff
      have hgood_le : ∀ rest : Fin m → F, mle diff rest ≠ 0 →
          (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card ≤ 1 := by
        intro rest hne
        have hlin : ∀ a : F, mle f (Fin.cons a rest) = mle f0 rest + a * mle diff rest := by
          intro a
          rw [mle_cons_fold]
          have hdm : mle diff rest = mle f1 rest - mle f0 rest := by
            have := mle_linear (1 : F) f1 (fun b => -f0 b) rest
            unfold mle diff at *
            simp_rw [sub_mul]
            rw [Finset.sum_sub_distrib]
          rw [hdm]; ring
        have hsub : Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0) ⊆
            {-(mle f0 rest) / mle diff rest} := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlin] at ha
          simp only [Finset.mem_singleton]
          have ha_mul : a * mle diff rest = -(mle f0 rest) := eq_neg_of_add_eq_zero_right ha
          exact eq_div_of_mul_eq hne ha_mul
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hsplit : ∑ rest : Fin m → F,
          (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card =
          (∑ rest ∈ Bad, (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card) +
          (∑ rest ∈ Badᶜ, (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card) := by
        rw [Finset.sum_add_sum_compl]
      rw [hsplit]
      have hsum_bad : ∑ rest ∈ Bad,
          (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card ≤
          Bad.card * Fintype.card F := by
        calc ∑ rest ∈ Bad, (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card
          ≤ ∑ _rest ∈ Bad, Fintype.card F := by
              apply Finset.sum_le_sum
              intro rest _
              exact le_trans (Finset.card_filter_le _ _) (by simp)
        _ = Bad.card * Fintype.card F := by simp
      have hsum_good : ∑ rest ∈ Badᶜ,
          (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card ≤
          (Fintype.card F) ^ m := by
        calc ∑ rest ∈ Badᶜ, (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card
          ≤ ∑ _rest ∈ Badᶜ, 1 := by
              apply Finset.sum_le_sum
              intro rest hrest
              simp only [Bad, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hrest
              exact hgood_le rest hrest
        _ = Badᶜ.card := by simp
        _ ≤ Fintype.card (Fin m → F) := Finset.card_le_univ _
        _ = (Fintype.card F) ^ m := by rw [Fintype.card_fun, Fintype.card_fin]
      have hbad_bound : Bad.card * Fintype.card F ≤ m * (Fintype.card F) ^ m := by
        cases m with
        | zero =>
          simp only [zero_mul, Nat.le_zero] at hBad_card
          rw [hBad_card]; simp
        | succ m' =>
          have h1 := Nat.mul_le_mul_right (Fintype.card F) hBad_card
          simp only [Nat.add_sub_cancel] at h1
          have hpow : (Fintype.card F) ^ m' * Fintype.card F = (Fintype.card F) ^ (m' + 1) := by
            rw [pow_succ]
          rw [mul_assoc, hpow] at h1
          exact h1
      calc
        (∑ rest ∈ Bad, (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card) +
          (∑ rest ∈ Badᶜ, (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card)
          ≤ Bad.card * Fintype.card F + (Fintype.card F) ^ m := Nat.add_le_add hsum_bad hsum_good
        _ ≤ m * (Fintype.card F) ^ m + (Fintype.card F) ^ m := Nat.add_le_add_right hbad_bound _
        _ = (m + 1) * (Fintype.card F) ^ ((m + 1) - 1) := by simp; ring
    · -- Case 2: diff = 0 everywhere, so f1 = f0! Then mle f (Fin.cons a rest) = mle f0 rest
      -- independent of a, and f0 ≠ 0 (since b0 gives f b0 ≠ 0)!
      have hf10 : ∀ b, f1 b = f0 b := by
        intro b
        have : diff b = 0 := by
          by_contra hne; exact hdiff ⟨b, hne⟩
        exact sub_eq_zero.mp this
      have hf0_nz : ∃ b, f0 b ≠ 0 := by
        refine ⟨Fin.tail b0, ?_⟩
        have hb0_eq : Fin.cons (b0 0) (Fin.tail b0) = b0 := Fin.cons_self_tail b0
        cases h0 : b0 0
        · rw [h0] at hb0_eq
          dsimp only [f0]; rwa [hb0_eq]
        · rw [h0] at hb0_eq
          rw [← hf10]; dsimp only [f1]; rwa [hb0_eq]
      have hconst : ∀ a rest, mle f (Fin.cons a rest) = mle f0 rest := by
        intro a rest
        rw [mle_cons_fold]
        have heq : mle f1 rest = mle f0 rest := by
          congr 1; funext b; exact hf10 b
        rw [heq]; ring
      let Z0 := Finset.univ.filter (fun rest : Fin m → F => mle f0 rest = 0)
      have hZ0 : Z0.card ≤ m * (Fintype.card F) ^ (m - 1) := ih f0 hf0_nz
      have hsum_eq : ∑ rest : Fin m → F,
          (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card =
          Z0.card * Fintype.card F := by
        have hrew : ∀ rest : Fin m → F,
            (Finset.univ.filter (fun a : F => mle f (Fin.cons a rest) = 0)).card =
            if mle f0 rest = 0 then Fintype.card F else 0 := by
          intro rest
          simp_rw [hconst]
          by_cases hz : mle f0 rest = 0 <;> simp [hz]
        simp_rw [hrew]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      rw [hsum_eq]
      cases m with
      | zero =>
        simp only [zero_mul, Nat.le_zero] at hZ0
        rw [hZ0]; simp
      | succ m' =>
        have h1 := Nat.mul_le_mul_right (Fintype.card F) hZ0
        simp only [Nat.add_sub_cancel] at h1
        have hpow : (Fintype.card F) ^ m' * Fintype.card F = (Fintype.card F) ^ (m' + 1) := by
          rw [pow_succ]
        rw [mul_assoc, hpow] at h1
        have hle2 : (m' + 1) * (Fintype.card F) ^ (m' + 1) ≤
            (m' + 1 + 1) * (Fintype.card F) ^ (m' + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        simpa using le_trans h1 hle2

/-- **Exact Multilinear Schwartz-Zippel Probability Bound (`≤ n / |F|` in `ℚ`)**:
    for any nonzero `f : (Fin n → Bool) → F`, the fraction of roots of `mle f` in `F^n` is `≤ n / |F|`. -/
theorem multilinear_schwartz_zippel_prob {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → F) (hnz : ∃ b, f b ≠ 0) :
    ((Finset.univ.filter (fun x : Fin n → F => mle f x = 0)).card : ℚ) /
      (Fintype.card (Fin n → F) : ℚ) ≤ (n : ℚ) / (Fintype.card F : ℚ) := by
  have hcard := multilinear_schwartz_zippel_card f hnz
  have htot : Fintype.card (Fin n → F) = (Fintype.card F) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [htot]
  have hFpos : 0 < Fintype.card F := Fintype.card_pos
  have hFposQ : (0 : ℚ) < Fintype.card F := Nat.cast_pos.mpr hFpos
  have hpow : (Fintype.card F : ℚ) ^ n = (Fintype.card F : ℚ) * (Fintype.card F : ℚ) ^ (n - 1) := by
    have hnk : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hnk, pow_succ]
    ring
  calc
    ((Finset.univ.filter (fun x : Fin n → F => mle f x = 0)).card : ℚ) /
        (((Fintype.card F) ^ n : ℕ) : ℚ)
      ≤ ((n * (Fintype.card F) ^ (n - 1) : ℕ) : ℚ) / (((Fintype.card F) ^ n : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)
    _ = (n : ℚ) * (Fintype.card F : ℚ) ^ (n - 1) / (Fintype.card F : ℚ) ^ n := by
        push_cast; rfl
    _ = (n : ℚ) / (Fintype.card F : ℚ) := by
        rw [hpow]
        have hne1 : (Fintype.card F : ℚ) ≠ 0 := ne_of_gt hFposQ
        have hne2 : (Fintype.card F : ℚ) ^ (n - 1) ≠ 0 := ne_of_gt (pow_pos hFposQ (n - 1))
        field_simp [hne1, hne2]

/-- **HyperPlonk `ZeroCheck` Completeness (EUROCRYPT 2023)**:
    if `f(b) = 0` on the entire Boolean hypercube `{0, 1}^n`, then for EVERY random challenge
    `α : Fin n → F`, the ZeroCheck sum `∑ b, f b * eqPoly b α` equals `0`. -/
theorem hyperplonk_zerocheck_completeness {F : Type*} [CommRing F] {n : ℕ}
    (f : (Fin n → Bool) → F) (hzero : ∀ b : Fin n → Bool, f b = 0) (α : Fin n → F) :
    ∑ b : Fin n → Bool, f b * eqPoly b α = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  rw [hzero b, zero_mul]

/-- **HyperPlonk `ZeroCheck` Soundness (`≤ n / |F|` in `ℚ`)**:
    if `f` is nonzero at ANY Boolean hypercube point `b`, then the probability over uniform
    `α ∈ F^n` that the ZeroCheck sum `∑ b, f b * eqPoly b α` vanishes is at most `n / |F|`. -/
theorem hyperplonk_zerocheck_soundness {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → F) (hbad : ∃ b : Fin n → Bool, f b ≠ 0) :
    ((Finset.univ.filter (fun α : Fin n → F => ∑ b : Fin n → Bool, f b * eqPoly b α = 0)).card : ℚ) /
      (Fintype.card (Fin n → F) : ℚ) ≤ (n : ℚ) / (Fintype.card F : ℚ) :=
  multilinear_schwartz_zippel_prob hn f hbad

/-! ## Section 3: Full Inductive LFKN (JACM 1992) `n`-Round Sum-Check Soundness (`≤ n * d / |F|`) -/

/-- Univariate polynomial root-counting bound: any nonzero `p : Polynomial F` of degree `≤ d`
    has at most `d` roots in a finite field `F`. -/
theorem univariate_roots_card_le_degree {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : Polynomial F) (d : ℕ) (hp : p ≠ 0) (hdeg : p.natDegree ≤ d) :
    (Finset.univ.filter (fun x : F => p.eval x = 0)).card ≤ d := by
  have hsub : Finset.univ.filter (fun x : F => p.eval x = 0) ⊆ p.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx
  calc
    (Finset.univ.filter (fun x : F => p.eval x = 0)).card
      ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ d := hdeg

/-- Recursive `n`-round Sum-Check interactive polynomial tree on `F` (used both for the
    honest partial-sum specification and for any arbitrary prover strategy). -/
inductive SumCheckTree (F : Type*) [Field F] : ℕ → Type _
  | leaf (val : F) : SumCheckTree F 0
  | node {n : ℕ} (poly : Polynomial F) (sub : F → SumCheckTree F n) : SumCheckTree F (n + 1)

/-- True sum associated with a `SumCheckTree` instance. -/
def SumCheckTree.trueSum {F : Type*} [Field F] : ∀ {n : ℕ}, SumCheckTree F n → F
  | 0, .leaf val => val
  | _ + 1, .node poly _ => poly.eval 0 + poly.eval 1

/-- Degree-`≤ d` well-formedness predicate for an arbitrary prover strategy tree. -/
def SumCheckTree.DegBound {F : Type*} [Field F] (d : ℕ) : ∀ {n : ℕ}, SumCheckTree F n → Prop
  | 0, .leaf _ => True
  | _ + 1, .node poly sub => poly.natDegree ≤ d ∧ ∀ r0 : F, (sub r0).DegBound d

/-- Honest partial-sum consistency predicate of per-variable degree `≤ d`:
    every round polynomial has degree `≤ d` and satisfies `poly(r0) = (sub r0).trueSum`. -/
def SumCheckTree.IsHonest {F : Type*} [Field F] (d : ℕ) : ∀ {n : ℕ}, SumCheckTree F n → Prop
  | 0, .leaf _ => True
  | _ + 1, .node poly sub =>
      poly.natDegree ≤ d ∧ ∀ r0 : F, poly.eval r0 = (sub r0).trueSum ∧ (sub r0).IsHonest d

/-- Decidable `Bool` verifier acceptance function for an `n`-round Sum-Check interaction
    between `spec` and arbitrary `prover` on initial claim `claim : F` and challenge vector `r`. -/
def sumCheckAccepts {F : Type*} [Field F] [DecidableEq F] :
    ∀ {n : ℕ}, SumCheckTree F n → SumCheckTree F n → F → (Fin n → F) → Bool
  | 0, .leaf val, .leaf _, claim, _ => decide (claim = val)
  | _ + 1, .node _ subS, .node polyP subP, claim, r =>
      decide (polyP.eval 0 + polyP.eval 1 = claim) &&
      sumCheckAccepts (subS (r 0)) (subP (r 0)) (polyP.eval (r 0)) (Fin.tail r)

/-- **LFKN Sum-Check Completeness**: an honest prover (`prover = spec`) passes EVERY round
    check and the final evaluation check for ALL challenge vectors `r : Fin n → F`. -/
theorem sumcheck_completeness {F : Type*} [Field F] [DecidableEq F] {d : ℕ} :
    ∀ {n : ℕ} (spec : SumCheckTree F n) (_ : spec.IsHonest d) (r : Fin n → F),
      sumCheckAccepts spec spec spec.trueSum r = true := by
  intro n spec
  induction spec with
  | leaf val =>
    intro _ r
    simp [sumCheckAccepts, SumCheckTree.trueSum]
  | node poly sub ih =>
    intro hhon r
    rcases hhon with ⟨_, hcons⟩
    simp only [sumCheckAccepts, SumCheckTree.trueSum, decide_true, Bool.true_and]
    have ⟨heq, hsub⟩ := hcons (r 0)
    rw [heq]
    exact ih (r 0) hsub (Fin.tail r)

/-- **LFKN (JACM 1992) Full Inductive `n`-Round Sum-Check Soundness Counting Bound**:
    for ANY honest `n`-round specification `spec` (`spec.IsHonest d`) and ANY degree-`≤ d`
    prover strategy `prover` claiming `claim ≠ spec.trueSum`, the number of accepting verifier
    challenge vectors `r : Fin n → F` is at most `n * d * |F| ^ (n - 1)`. -/
theorem sumcheck_soundness_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} :
    ∀ {n : ℕ} (spec : SumCheckTree F n) (_ : spec.IsHonest d)
      (prover : SumCheckTree F n) (_ : prover.DegBound d)
      (claim : F) (_ : claim ≠ spec.trueSum),
      (Finset.univ.filter (fun r : Fin n → F => sumCheckAccepts spec prover claim r = true)).card ≤
        n * d * (Fintype.card F) ^ (n - 1) := by
  intro n spec
  induction spec with
  | leaf val =>
    intro _ prover _ claim hfalse
    cases prover with
    | leaf pval =>
      have hemp : Finset.univ.filter (fun r : Fin 0 → F =>
          sumCheckAccepts (.leaf val) (.leaf pval) claim r = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _
        simp [sumCheckAccepts]
        exact hfalse
      rw [hemp, Finset.card_empty]
      simp
  | @node m honestPoly sub ih =>
    intro hhon prover hdegP claim hfalse
    rcases hhon with ⟨hdeg, hcons⟩
    cases prover with
    | node poly next =>
      rcases hdegP with ⟨hpoly_deg, hnext_deg⟩
      by_cases hsum_ok : poly.eval 0 + poly.eval 1 = claim
      · have hpne : poly ≠ honestPoly := by
          intro heq
          apply hfalse
          rw [← hsum_ok, heq]; rfl
        have hdiff_ne : poly - honestPoly ≠ 0 := sub_ne_zero.mpr hpne
        have hdiff_deg : (poly - honestPoly).natDegree ≤ d :=
          le_trans (Polynomial.natDegree_sub_le _ _) (max_le hpoly_deg hdeg)
        let e : (F × (Fin m → F)) ≃ (Fin (m + 1) → F) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun x => (x 0, Fin.tail x)
            left_inv := fun p => Prod.ext (by simp) (by funext i; simp [Fin.tail])
            right_inv := fun x => Fin.cons_self_tail x }
        have hcard_eq :
            (Finset.univ.filter (fun r : Fin (m + 1) → F =>
              sumCheckAccepts (.node honestPoly sub) (.node poly next) claim r = true)).card =
            ∑ r0 : F, (Finset.univ.filter (fun rest : Fin m → F =>
              sumCheckAccepts (sub r0) (next r0) (poly.eval r0) rest = true)).card := by
          have h1 : (Finset.univ.filter (fun r : Fin (m + 1) → F =>
              sumCheckAccepts (.node honestPoly sub) (.node poly next) claim r = true)).card =
              (Finset.univ.filter (fun p : F × (Fin m → F) =>
                sumCheckAccepts (sub p.1) (next p.1) (poly.eval p.1) p.2 = true)).card := by
            refine Finset.card_bij (fun r _ => e.symm r) ?_ ?_ ?_
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, sumCheckAccepts,
                Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
              exact hr.2
            · intro r1 _ r2 _ h; exact e.symm.injective h
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              refine ⟨e p, ?_, e.symm_apply_apply p⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, sumCheckAccepts,
                Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨hsum_ok, ?_⟩
              have h0 : e p 0 = p.1 := by simp [e]
              have ht : Fin.tail (e p) = p.2 := by funext i; simp [e, Fin.tail]
              rwa [h0, ht]
          rw [h1, Finset.card_filter, Fintype.sum_prod_type]
          congr 1; funext r0; rw [Finset.card_filter]
        rw [hcard_eq]
        let Lucky := Finset.univ.filter (fun r0 : F => (poly - honestPoly).eval r0 = 0)
        have hLucky_card : Lucky.card ≤ d :=
          univariate_roots_card_le_degree (poly - honestPoly) d hdiff_ne hdiff_deg
        rw [← Finset.sum_add_sum_compl Lucky]
        have hsum_lucky : ∑ r0 ∈ Lucky,
            (Finset.univ.filter (fun rest : Fin m → F =>
              sumCheckAccepts (sub r0) (next r0) (poly.eval r0) rest = true)).card ≤
            d * (Fintype.card F) ^ m := by
          calc ∑ r0 ∈ Lucky, (Finset.univ.filter (fun rest : Fin m → F =>
                sumCheckAccepts (sub r0) (next r0) (poly.eval r0) rest = true)).card
            ≤ ∑ _r0 ∈ Lucky, (Fintype.card F) ^ m := by
                apply Finset.sum_le_sum
                intro r0 _
                calc (Finset.univ.filter _).card ≤ Fintype.card (Fin m → F) := Finset.card_le_univ _
                _ = (Fintype.card F) ^ m := by rw [Fintype.card_fun, Fintype.card_fin]
          _ = Lucky.card * (Fintype.card F) ^ m := by simp
          _ ≤ d * (Fintype.card F) ^ m := Nat.mul_le_mul_right _ hLucky_card
        have hsum_unlucky : ∑ r0 ∈ Luckyᶜ,
            (Finset.univ.filter (fun rest : Fin m → F =>
              sumCheckAccepts (sub r0) (next r0) (poly.eval r0) rest = true)).card ≤
            m * d * (Fintype.card F) ^ m := by
          have hstep : ∀ r0 ∈ Luckyᶜ,
              (Finset.univ.filter (fun rest : Fin m → F =>
                sumCheckAccepts (sub r0) (next r0) (poly.eval r0) rest = true)).card ≤
              m * d * (Fintype.card F) ^ (m - 1) := by
            intro r0 hr0
            simp only [Lucky, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              Polynomial.eval_sub] at hr0
            have ⟨heq_sub, hhon_sub⟩ := hcons r0
            have hne_sub : poly.eval r0 ≠ (sub r0).trueSum := by
              rw [← heq_sub]
              exact sub_ne_zero.mp hr0
            exact ih r0 hhon_sub (next r0) (hnext_deg r0) (poly.eval r0) hne_sub
          calc ∑ r0 ∈ Luckyᶜ, (Finset.univ.filter (fun rest : Fin m → F =>
                sumCheckAccepts (sub r0) (next r0) (poly.eval r0) rest = true)).card
            ≤ ∑ _r0 ∈ Luckyᶜ, m * d * (Fintype.card F) ^ (m - 1) := Finset.sum_le_sum hstep
          _ = Luckyᶜ.card * (m * d * (Fintype.card F) ^ (m - 1)) := by simp
          _ ≤ Fintype.card F * (m * d * (Fintype.card F) ^ (m - 1)) :=
              Nat.mul_le_mul_right _ (Finset.card_le_univ _)
          _ ≤ m * d * (Fintype.card F) ^ m := by
              cases m with
              | zero => simp
              | succ m' =>
                simp only [Nat.add_sub_cancel]
                have hpow : Fintype.card F * ((m' + 1) * d * (Fintype.card F) ^ m') =
                    (m' + 1) * d * (Fintype.card F) ^ (m' + 1) := by
                  rw [pow_succ]; ring
                rw [hpow]
        calc
          (∑ r0 ∈ Lucky, _) + (∑ r0 ∈ Luckyᶜ, _)
            ≤ d * (Fintype.card F) ^ m + m * d * (Fintype.card F) ^ m :=
              Nat.add_le_add hsum_lucky hsum_unlucky
          _ = (m + 1) * d * (Fintype.card F) ^ ((m + 1) - 1) := by simp; ring
      · have hemp : Finset.univ.filter (fun r : Fin (m + 1) → F =>
            sumCheckAccepts (.node honestPoly sub) (.node poly next) claim r = true) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro r _
          simp [sumCheckAccepts, hsum_ok]
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _

/-- **LFKN (JACM 1992) Exact `n`-Round Sum-Check Soundness Probability in `ℚ`**:
    for `n ≥ 1`, any degree-`≤ d` cheating prover starting from `claim ≠ spec.trueSum`
    is accepted with probability strictly **`≤ (n * d) / |F|`** over uniform `r ∈ F^n`. -/
theorem sumcheck_soundness_prob_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (hn : 1 ≤ n)
    (spec : SumCheckTree F n) (hhon : spec.IsHonest d)
    (prover : SumCheckTree F n) (hdegP : prover.DegBound d)
    (claim : F) (hfalse : claim ≠ spec.trueSum) :
    ((Finset.univ.filter (fun r : Fin n → F => sumCheckAccepts spec prover claim r = true)).card : ℚ) /
      (Fintype.card (Fin n → F) : ℚ) ≤ ((n * d : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  have hcard := sumcheck_soundness_card_le spec hhon prover hdegP claim hfalse
  have htot : Fintype.card (Fin n → F) = (Fintype.card F) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [htot]
  have hFpos : 0 < Fintype.card F := Fintype.card_pos
  have hFposQ : (0 : ℚ) < Fintype.card F := Nat.cast_pos.mpr hFpos
  have hpow : (Fintype.card F : ℚ) ^ n = (Fintype.card F : ℚ) * (Fintype.card F : ℚ) ^ (n - 1) := by
    have hnk : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hnk, pow_succ]
    ring
  calc
    ((Finset.univ.filter (fun r : Fin n → F => sumCheckAccepts spec prover claim r = true)).card : ℚ) /
        (((Fintype.card F) ^ n : ℕ) : ℚ)
      ≤ ((n * d * (Fintype.card F) ^ (n - 1) : ℕ) : ℚ) / (((Fintype.card F) ^ n : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)
    _ = ((n * d : ℕ) : ℚ) * (Fintype.card F : ℚ) ^ (n - 1) / (Fintype.card F : ℚ) ^ n := by
        push_cast; rfl
    _ = ((n * d : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
        rw [hpow]
        have hne1 : (Fintype.card F : ℚ) ≠ 0 := ne_of_gt hFposQ
        have hne2 : (Fintype.card F : ℚ) ^ (n - 1) ≠ 0 := ne_of_gt (pow_pos hFposQ (n - 1))
        field_simp [hne1, hne2]

/-! ## Section 4: Elliptic-Curve Multilinear Polynomial Commitment Binding -/

/-- Elliptic-curve scalar multiplication `a • P` via `ZMod r`. -/
def ecMul {G : Type*} [AddCommGroup G] {r : ℕ} (a : ZMod r) (P : G) : G :=
  a.val • P

/-- Vector / Multilinear polynomial commitment `mleCommit Gs f = ∑ b ∈ {0,1}^n, [f b](Gs b)`. -/
def mleCommit {G : Type*} [AddCommGroup G] {r n : ℕ}
    (Gs : (Fin n → Bool) → G) (f : (Fin n → Bool) → ZMod r) : G :=
  ∑ b : Fin n → Bool, ecMul (f b) (Gs b)

private theorem ecMul_add_local {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (hord : ∀ X : G, r • X = 0) (a b : ZMod r) (P : G) :
    ecMul (a + b) P = ecMul a P + ecMul b P := by
  unfold ecMul
  rw [ZMod.val_add, ← add_nsmul]
  have h1 : (a.val + b.val) • P = ((a.val + b.val) % r) • P := by
    conv_lhs => rw [← Nat.div_add_mod (a.val + b.val) r]
    rw [add_nsmul, mul_comm r _, mul_nsmul, hord, zero_add]
  exact h1.symm

private theorem ecMul_neg_local {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (hord : ∀ X : G, r • X = 0) (a : ZMod r) (P : G) :
    ecMul (-a) P = -ecMul a P := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add_local hord, neg_add_cancel]
  simp [ecMul]

private theorem ecMul_mul_local {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (hord : ∀ X : G, r • X = 0) (a b : ZMod r) (P : G) :
    ecMul (a * b) P = ecMul a (ecMul b P) := by
  unfold ecMul
  rw [ZMod.val_mul, ← mul_nsmul, mul_comm b.val a.val]
  have h1 : (a.val * b.val) • P = ((a.val * b.val) % r) • P := by
    conv_lhs => rw [← Nat.div_add_mod (a.val * b.val) r]
    rw [add_nsmul, mul_comm r _, mul_nsmul, hord, zero_add]
  exact h1.symm

/-- **MLE Commitment Additive Homomorphism**: `Com(f + g) = Com(f) + Com(g)`. -/
theorem mleCommit_add {G : Type*} [AddCommGroup G] {r n : ℕ} [Fact r.Prime]
    (hord : ∀ X : G, r • X = 0) (Gs : (Fin n → Bool) → G)
    (f g : (Fin n → Bool) → ZMod r) :
    mleCommit Gs (fun b => f b + g b) = mleCommit Gs f + mleCommit Gs g := by
  unfold mleCommit
  simp_rw [ecMul_add_local hord]
  rw [Finset.sum_add_distrib]

/-- **MLE Commitment Scalar Homomorphism**: `Com(c • f) = [c]Com(f)`. -/
theorem mleCommit_smul {G : Type*} [AddCommGroup G] {r n : ℕ} [Fact r.Prime]
    (hord : ∀ X : G, r • X = 0) (Gs : (Fin n → Bool) → G)
    (c : ZMod r) (f : (Fin n → Bool) → ZMod r) :
    mleCommit Gs (fun b => c * f b) = ecMul c (mleCommit Gs f) := by
  unfold mleCommit
  simp_rw [ecMul_mul_local hord]
  unfold ecMul
  rw [Finset.smul_sum]

/-- **Constructive Discrete-Log-Relation Extraction from MLE Commitment Binding Collision**:
    any two distinct multilinear tables `f1 ≠ f2` producing the same commitment
    `mleCommit Gs f1 = mleCommit Gs f2` constructively yield a nontrivial discrete-log relation
    `∑ b, [f1 b - f2 b](Gs b) = 0` with `∃ b0, f1 b0 - f2 b0 ≠ 0`. -/
theorem mleCommit_binding_dlog_relation {G : Type*} [AddCommGroup G] {r n : ℕ} [Fact r.Prime]
    (hord : ∀ X : G, r • X = 0) (Gs : (Fin n → Bool) → G)
    (f1 f2 : (Fin n → Bool) → ZMod r)
    (hneq : f1 ≠ f2) (hcoll : mleCommit Gs f1 = mleCommit Gs f2) :
    mleCommit Gs (fun b => f1 b - f2 b) = 0 ∧ ∃ b0 : Fin n → Bool, f1 b0 - f2 b0 ≠ 0 := by
  constructor
  · unfold mleCommit
    have hrew : ∀ b, ecMul (f1 b - f2 b) (Gs b) = ecMul (f1 b) (Gs b) - ecMul (f2 b) (Gs b) := by
      intro b
      rw [sub_eq_add_neg, ecMul_add_local hord, ecMul_neg_local hord, ← sub_eq_add_neg]
    simp_rw [hrew, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hcoll
  · by_contra hall
    apply hneq
    funext b
    by_contra hne
    exact hall ⟨b, sub_ne_zero.mpr hne⟩

/-- **1-Variable (2-Basis) MLE Commitment Direct DLOG Extraction**:
    when `n = 1` with `G_1 = [s]G_0` (`G_0 ≠ 0`), any binding collision between distinct
    tables `f1 ≠ f2` constructively extracts the exact discrete logarithm `s = -(f1 false - f2 false) / (f1 true - f2 true)`. -/
theorem mleCommit_1var_dlog_extraction {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (hord : ∀ X : G, r • X = 0) (P : G) (hP : P ≠ 0) (s : ZMod r)
    (f1 f2 : (Fin 1 → Bool) → ZMod r)
    (hneq : f1 ≠ f2)
    (hcoll : mleCommit (fun b => if b 0 then ecMul s P else P) f1 =
             mleCommit (fun b => if b 0 then ecMul s P else P) f2) :
    let b0 : Fin 1 → Bool := fun _ => false
    let b1 : Fin 1 → Bool := fun _ => true
    f1 b1 - f2 b1 ≠ 0 ∧ s = -(f1 b0 - f2 b0) / (f1 b1 - f2 b1) := by
  dsimp only
  let Gs : (Fin 1 → Bool) → G := fun b => if b 0 then ecMul s P else P
  have ⟨hrel, hex⟩ := mleCommit_binding_dlog_relation hord Gs f1 f2 hneq hcoll
  let b0 : Fin 1 → Bool := fun _ => false
  let b1 : Fin 1 → Bool := fun _ => true
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {b0, b1} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hv : v 0
    · left; funext i; rw [Fin.eq_zero i]; exact hv
    · right; funext i; rw [Fin.eq_zero i]; exact hv
  have hbne : b0 ≠ b1 := by
    intro h; have := congrFun h 0; simp [b0, b1] at this
  unfold mleCommit at hrel
  rw [huniv, Finset.sum_pair hbne] at hrel
  have hG0 : Gs b0 = P := by simp [Gs, b0]
  have hG1 : Gs b1 = ecMul s P := by simp [Gs, b1]
  rw [hG0, hG1, ← ecMul_mul_local hord, ← ecMul_add_local hord] at hrel
  have hcoeff0 : (f1 b0 - f2 b0) + (f1 b1 - f2 b1) * s = 0 := by
    by_contra hc
    have h1 : ecMul (((f1 b0 - f2 b0) + (f1 b1 - f2 b1) * s)⁻¹ *
        ((f1 b0 - f2 b0) + (f1 b1 - f2 b1) * s)) P = P := by
      rw [inv_mul_cancel₀ hc]
      have hr : 1 < r := (Fact.out : r.Prime).one_lt
      simp [ecMul, ZMod.val_one'' (ne_of_gt hr)]
    rw [ecMul_mul_local hord, hrel] at h1
    simp [ecMul] at h1
    exact hP h1.symm
  have hd1_ne : f1 b1 - f2 b1 ≠ 0 := by
    intro hd1
    rw [hd1, zero_mul, add_zero] at hcoeff0
    rcases hex with ⟨v, hv⟩
    cases hv0 : v 0
    · have hveq : v = b0 := by funext i; rw [Fin.eq_zero i]; exact hv0
      rw [hveq] at hv; exact hv hcoeff0
    · have hveq : v = b1 := by funext i; rw [Fin.eq_zero i]; exact hv0
      rw [hveq] at hv; exact hv hd1
  refine ⟨hd1_ne, ?_⟩
  have hmul : (f1 b1 - f2 b1) * s = -(f1 b0 - f2 b0) := eq_neg_of_add_eq_zero_right hcoeff0
  exact eq_div_of_mul_eq hd1_ne (by rw [mul_comm]; exact hmul)

end MultivariateSumcheck
