import Mathlib

/-!
# Perron–Frobenius Theorem (1907 / 1912) & Collatz–Wielandt Min-Max Theory

Standalone Lean 4 + Mathlib formalization proved 100% from scratch for every
strictly positive `n × n` real matrix `A` (`n ≥ 1`, `∀ i j, 0 < A i j`),
without Brouwer's fixed-point theorem or Jordan normal form:

1. **Compact Simplex & Projective Map**: Compactness and nonemptiness of the
   probability simplex `Δ_n`, continuity of the normalized positive map
   `T(x) = (A x) / (∑_i (A x)_i)` into the strictly positive interior of `Δ_n`,
   and self-contained continuity of finite `Finset.inf'`.
2. **Perron's Existence Theorem (`perron_exists_pos_eigenpair`)**: Maximizing
   the Collatz–Wielandt ratio `cw(y) = min_i (A y)_i / y_i` on the compact
   strictly positive image `T '' Δ_n` directly produces an eigenvalue `ρ > 0`
   and strictly positive eigenvector `v > 0` (`∑_i v_i = 1`, `A v = ρ • v`).
3. **Left Perron Eigenvector & Collatz–Wielandt Bounds (`collatz_wielandt_bounds`)**:
   Applying Perron existence to `Aᵀ` yields a strictly positive left eigenvector
   `w > 0` for the SAME eigenvalue `ρ`, proving `min_i (A x)_i / x_i ≤ ρ ≤ max_i (A x)_i / x_i`
   and row-sum bounds `min_i ∑_j A_{ij} ≤ ρ ≤ max_i ∑_j A_{ij}`.
4. **Real & Complex Geometric Simplicity (`perron_eigenspace_one_dim`, `perron_complex_eigenspace_one_dim`)**:
   Minimum-ratio subtraction proves every real or complex `ρ`-eigenvector is a
   scalar multiple of `v`.
5. **Wielandt Spectral Dominance (`wielandt_spectral_bound`)**: Every complex
   eigenvalue `μ` of any matrix `B` with `‖B i j‖ ≤ A i j` satisfies `‖μ‖ ≤ ρ`.
6. **Strict Perron Spectral Gap (`perron_strict_spectral_gap`)**: Every complex
   eigenvalue `μ` of `A` satisfies `‖μ‖ ≤ ρ`, and if `‖μ‖ = ρ` then `μ = (ρ : ℂ)`
   (proved from scratch via unit-phase triangle-equality alignment!).
-/

namespace PerronFrobenius

/-! ### Part 1: Matrix-Vector Action & Self-Contained Continuity Helpers -/

/-- Real matrix-vector product `(A *ᵥ x) i = ∑ j, A i j * x j`. -/
def mulVecR {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, A i j * x j

/-- Complex matrix-vector product for a real matrix `A` acting on `u : Fin n → ℂ`. -/
def mulVecC {n : ℕ} (A : Fin n → Fin n → ℝ) (u : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∑ j : Fin n, (A i j : ℂ) * u j

/-- The finite probability simplex `Δ_n = {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}`. -/
def Simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i : Fin n, x i) = 1}

/-- Self-contained continuity of finite sums of continuous functions. -/
private lemma continuous_sum_aux {X : Type*} [TopologicalSpace X] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s has ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_insert has
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Self-contained continuity of finite `Finset.inf'` on a subtype/space. -/
private lemma continuous_inf'_aux {X : Type*} [TopologicalSpace X] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | @cons a s has hs ih =>
    have hEq : (fun x => (Finset.cons a s has).inf' (Finset.cons_nonempty has) (fun i => f i x)) =
        (fun x => min (f a x) (s.inf' hs (fun i => f i x))) := by
      funext x
      exact Finset.inf'_cons (H := hs) (f := fun i => f i x)
    rw [hEq]
    exact (hf a (Finset.mem_cons_self a s)).min
      (ih (fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))))

/-- `Simplex n` is nonempty whenever `1 ≤ n`. -/
private lemma simplex_nonempty {n : ℕ} (hn : 1 ≤ n) : (Simplex n).Nonempty := by
  let e0 : Fin n → ℝ := fun i => if i = ⟨0, hn⟩ then 1 else 0
  refine ⟨e0, fun i => ?_, ?_⟩
  · dsimp only [e0]; split_ifs <;> norm_num
  · dsimp only [e0]; simp

/-- `Simplex n` is compact in `Fin n → ℝ`. -/
private lemma simplex_isCompact (n : ℕ) : IsCompact (Simplex n) := by
  have hbox : IsCompact {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
    have : {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} =
        Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
      ext x; simp [Pi.le_def, forall_and]
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : Simplex n ⊆ {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
    rintro x ⟨hnn, hsum⟩ i
    refine ⟨hnn i, ?_⟩
    have hle : x i ≤ ∑ j : Fin n, x j :=
      Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    linarith
  have hclosed : IsClosed (Simplex n) := by
    have h1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
      have : {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin n, {x | 0 ≤ x i} := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin n → ℝ | (∑ i : Fin n, x i) = 1} :=
      isClosed_eq (continuous_sum_aux Finset.univ (fun i (x : Fin n → ℝ) => x i)
        (fun i _ => continuous_apply i)) continuous_const
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

/-- If `A > 0` and `x ≥ 0` is nonzero (some `x k > 0`), then `(A *ᵥ x) i > 0` for EVERY `i`. -/
private lemma mulVecR_pos_of_nonneg_exists_pos {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j)
    {k : Fin n} (hk : 0 < x k) (i : Fin n) :
    0 < mulVecR A x i := by
  unfold mulVecR
  have hterm : 0 < A i k * x k := mul_pos (hA i k) hk
  have hle : A i k * x k ≤ ∑ j : Fin n, A i j * x j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hA i j)) (hx j)) (Finset.mem_univ k)
  linarith

/-- For any `x ∈ Simplex n`, there exists `k` with `0 < x k`. -/
private lemma simplex_exists_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Simplex n) :
    ∃ k : Fin n, 0 < x k := by
  by_contra hno
  push Not at hno
  have hzero : ∀ i : Fin n, x i = 0 := fun i => le_antisymm (hno i) (hx.1 i)
  have hsum : (∑ i : Fin n, x i) = 0 := Finset.sum_eq_zero fun i _ => hzero i
  linarith [hx.2]

/-! ### Part 2: Perron's Existence Theorem via Collatz–Wielandt Maximization -/

/-- **Perron's Existence Theorem (1907)** (proved 100% from scratch via Wielandt's
    compact Collatz–Wielandt maximization on the positive image `T '' Δ_n`):
    Every strictly positive `n × n` real matrix `A` (`n ≥ 1`) admits an eigenvalue `ρ > 0`
    and a strictly positive eigenvector `v : Fin n → ℝ` (`∀ i, 0 < v i`, `∑ i, v i = 1`,
    `A *ᵥ v = ρ • v`). -/
theorem perron_exists_pos_eigenpair {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) :
    ∃ (ρ : ℝ) (v : Fin n → ℝ), 0 < ρ ∧ (∀ i, 0 < v i) ∧ (∑ i, v i) = 1 ∧
      ∀ i, mulVecR A v i = ρ * v i := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  -- Projective normalization map `T : (Fin n → ℝ) → (Fin n → ℝ)`
  let sumA : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin n, mulVecR A x i
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => mulVecR A x i / sumA x
  have hmul_cont : ∀ i : Fin n, Continuous (fun x => mulVecR A x i) := fun i =>
    continuous_sum_aux Finset.univ (fun j (x : Fin n → ℝ) => A i j * x j)
      (fun j _ => continuous_const.mul (continuous_apply j))
  have hsumA_cont : Continuous sumA :=
    continuous_sum_aux Finset.univ (fun i x => mulVecR A x i) (fun i _ => hmul_cont i)
  have hAx_pos : ∀ x ∈ Simplex n, ∀ i : Fin n, 0 < mulVecR A x i := by
    intro x hx i
    obtain ⟨k, hk⟩ := simplex_exists_pos hx
    exact mulVecR_pos_of_nonneg_exists_pos hA hx.1 hk i
  have hsumA_pos : ∀ x ∈ Simplex n, 0 < sumA x := fun x hx =>
    Finset.sum_pos (fun i _ => hAx_pos x hx i) hne
  have hT_pos : ∀ x ∈ Simplex n, ∀ i : Fin n, 0 < T x i := fun x hx i =>
    div_pos (hAx_pos x hx i) (hsumA_pos x hx)
  have hT_simplex : ∀ x ∈ Simplex n, T x ∈ Simplex n := by
    intro x hx
    refine ⟨fun i => le_of_lt (hT_pos x hx i), ?_⟩
    dsimp only [T]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (hsumA_pos x hx))
  -- Collatz–Wielandt objective composed with `T`: `ψ(x) = min_i (A (T x))_i / (T x)_i` on compact `Δ_n`!
  let ψ : (Fin n → ℝ) → ℝ := fun x =>
    Finset.univ.inf' hne fun i => mulVecR A (T x) i / T x i
  -- Continuity of `T` on `Simplex n` (via `ContinuousOn`)!
  have hT_contOn : ContinuousOn T (Simplex n) := by
    rw [continuousOn_pi]
    intro i
    exact (hmul_cont i).continuousOn.div hsumA_cont.continuousOn
      (fun x hx => ne_of_gt (hsumA_pos x hx))
  have hψ_contOn : ContinuousOn ψ (Simplex n) := by
    -- Express `ψ` on the subtype `Simplex n` to reuse `continuous_inf'_aux` cleanly!
    rw [continuousOn_iff_continuous_restrict]
    have hcomp : ∀ i : Fin n, Continuous (fun x : Simplex n => mulVecR A (T x.1) i / T x.1 i) := by
      intro i
      have hT_sub : Continuous (fun x : Simplex n => T x.1) :=
        continuousOn_iff_continuous_restrict.mp hT_contOn
      have hnum : Continuous (fun x : Simplex n => mulVecR A (T x.1) i) :=
        (hmul_cont i).comp hT_sub
      have hden : Continuous (fun x : Simplex n => T x.1 i) :=
        (continuous_apply i).comp hT_sub
      exact hnum.div hden (fun x => ne_of_gt (hT_pos x.1 x.2 i))
    exact continuous_inf'_aux Finset.univ hne (fun i (x : Simplex n) => mulVecR A (T x.1) i / T x.1 i)
      (fun i _ => hcomp i)
  -- Maximize `ψ` on the compact nonempty `Simplex n`!
  obtain ⟨x₀, hx₀S, hx₀_max⟩ := (simplex_isCompact n).exists_isMaxOn (simplex_nonempty hn) hψ_contOn
  let v : Fin n → ℝ := T x₀
  let ρ : ℝ := ψ x₀
  have hvS : v ∈ Simplex n := hT_simplex x₀ hx₀S
  have hv_pos : ∀ i, 0 < v i := hT_pos x₀ hx₀S
  have hAv_pos : ∀ i, 0 < mulVecR A v i := hAx_pos v hvS
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ, ψ]
    rw [Finset.lt_inf'_iff]
    intro i _
    exact div_pos (hAv_pos i) (hv_pos i)
  have hρ_le : ∀ i, ρ * v i ≤ mulVecR A v i := by
    intro i
    have h1 : ρ ≤ mulVecR A v i / v i :=
      Finset.inf'_le (f := fun j => mulVecR A v j / v j) (Finset.mem_univ i)
    exact (le_div_iff₀ (hv_pos i)).mp h1
  -- Key Wielandt step: if `∃ k, ρ * v k < (A v)_k`, then `ψ(v) > ρ = ψ(x₀)`, contradicting maximality!
  have heigen : ∀ i, mulVecR A v i = ρ * v i := by
    by_contra hnot
    push Not at hnot
    obtain ⟨k, hk_ne⟩ := hnot
    have hk_lt : ρ * v k < mulVecR A v k := lt_of_le_of_ne (hρ_le k) (Ne.symm hk_ne)
    let w : Fin n → ℝ := fun j => mulVecR A v j - ρ * v j
    have hw_nn : ∀ j, 0 ≤ w j := fun j => sub_nonneg.mpr (hρ_le j)
    have hw_k : 0 < w k := sub_pos.mpr hk_lt
    -- For every `i`, `0 < (A w)_i = (A (A v))_i - ρ * (A v)_i`!
    have hAw_pos : ∀ i, 0 < mulVecR A (mulVecR A v) i - ρ * mulVecR A v i := by
      intro i
      have hpos := mulVecR_pos_of_nonneg_exists_pos hA hw_nn hw_k i
      have hlin : mulVecR A w i = mulVecR A (mulVecR A v) i - ρ * mulVecR A v i := by
        unfold mulVecR
        simp only [w, mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      linarith
    -- Hence for every `i`, `ρ < (A (T v))_i / (T v)_i`!
    have hstrict : ∀ i, ρ < mulVecR A (T v) i / T v i := by
      intro i
      have hspos : 0 < sumA v := hsumA_pos v hvS
      have hAv_i : 0 < mulVecR A v i := hAv_pos i
      have hscale : mulVecR A (T v) i = mulVecR A (mulVecR A v) i / sumA v := by
        dsimp only [T]
        change (∑ j : Fin n, A i j * (mulVecR A v j / sumA v)) = (∑ j : Fin n, A i j * mulVecR A v j) / sumA v
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have hdiv_eq : mulVecR A (T v) i / T v i = mulVecR A (mulVecR A v) i / mulVecR A v i := by
        rw [hscale]
        dsimp only [T]
        exact div_div_div_cancel_right₀ (ne_of_gt hspos) _ _
      rw [hdiv_eq, lt_div_iff₀ hAv_i]
      linarith [hAw_pos i]
    have hψ_gt : ρ < ψ v := by
      dsimp only [ψ]
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hstrict i
    have hψ_le : ψ v ≤ ρ := hx₀_max hvS
    linarith
  exact ⟨ρ, v, hρ_pos, hv_pos, hvS.2, heigen⟩

/-! ### Part 3: Left Perron Eigenvector, Collatz–Wielandt Min-Max, & Row-Sum Bounds -/

/-- Dot product adjointness: `∑ i, w i * (A *ᵥ x) i = ∑ j, (Aᵀ *ᵥ w) j * x j`. -/
private lemma dot_mulVecR_transpose {n : ℕ} (A : Fin n → Fin n → ℝ) (w x : Fin n → ℝ) :
    (∑ i : Fin n, w i * mulVecR A x i) = ∑ j : Fin n, mulVecR (fun i j => A j i) w j * x j := by
  unfold mulVecR
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Existence of Strictly Positive Left Perron Eigenvector** for the SAME eigenvalue `ρ`. -/
theorem perron_left_eigenvector {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) {ρ : ℝ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (heig : ∀ i, mulVecR A v i = ρ * v i) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∀ j, mulVecR (fun i j => A j i) w j = ρ * w j := by
  obtain ⟨ρ', w, _, hw_pos, _, hw_eig⟩ :=
    perron_exists_pos_eigenpair hn (A := fun i j => A j i) (fun i j => hA j i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hdot_pos : 0 < ∑ i : Fin n, w i * v i :=
    Finset.sum_pos (fun i _ => mul_pos (hw_pos i) (hv i)) hne
  have h1 : ∑ i : Fin n, w i * mulVecR A v i = ρ * ∑ i : Fin n, w i * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [heig i]; ring
  have h2 : ∑ j : Fin n, mulVecR (fun i j => A j i) w j * v j = ρ' * ∑ j : Fin n, w j * v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw_eig j]; ring
  have hEq : ρ * ∑ i : Fin n, w i * v i = ρ' * ∑ i : Fin n, w i * v i := by
    rw [← h1, dot_mulVecR_transpose, h2]
  have hρ_eq : ρ' = ρ := by
    have : (ρ' - ρ) * ∑ i : Fin n, w i * v i = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  exact ⟨w, hw_pos, fun j => by rw [hw_eig j, hρ_eq]⟩

/-- **Collatz–Wielandt Min-Max Bounds**: for ANY nonzero nonnegative vector `x ≥ 0`:
    - if `∀ i, λ * x i ≤ (A *ᵥ x) i`, then `λ ≤ ρ`;
    - if `∀ i, (A *ᵥ x) i ≤ μ * x i`, then `ρ ≤ μ`. -/
theorem collatz_wielandt_bounds {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) {ρ : ℝ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (heig : ∀ i, mulVecR A v i = ρ * v i)
    {x : Fin n → ℝ} (hx_nn : ∀ i, 0 ≤ x i) {k : Fin n} (hxk : 0 < x k) :
    (∀ lam : ℝ, (∀ i, lam * x i ≤ mulVecR A x i) → lam ≤ ρ) ∧
    (∀ mu : ℝ, (∀ i, mulVecR A x i ≤ mu * x i) → ρ ≤ mu) := by
  obtain ⟨w, hw_pos, hw_eig⟩ := perron_left_eigenvector hn hA hv heig
  have hdot_pos : 0 < ∑ i : Fin n, w i * x i := by
    have hterm : 0 < w k * x k := mul_pos (hw_pos k) hxk
    have hle : w k * x k ≤ ∑ i : Fin n, w i * x i :=
      Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (hw_pos i)) (hx_nn i)) (Finset.mem_univ k)
    linarith
  have hdot_A : ∑ i : Fin n, w i * mulVecR A x i = ρ * ∑ i : Fin n, w i * x i := by
    rw [dot_mulVecR_transpose, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw_eig j]; ring
  constructor
  · intro lam hlam
    have hsum : lam * ∑ i : Fin n, w i * x i ≤ ∑ i : Fin n, w i * mulVecR A x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (hlam i) (le_of_lt (hw_pos i))
      linarith
    rw [hdot_A] at hsum
    nlinarith
  · intro mu hmu
    have hsum : ∑ i : Fin n, w i * mulVecR A x i ≤ mu * ∑ i : Fin n, w i * x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (hmu i) (le_of_lt (hw_pos i))
      linarith
    rw [hdot_A] at hsum
    nlinarith

/-- **Frobenius Row-Sum Bounds**: the Perron root `ρ` lies between the minimum and
    maximum row sums of `A`. -/
theorem perron_row_sum_bounds {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) {ρ : ℝ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (heig : ∀ i, mulVecR A v i = ρ * v i) :
    (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ∑ j : Fin n, A i j)) ≤ ρ ∧
    ρ ≤ (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ∑ j : Fin n, A i j)) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨hlo, hhi⟩ := collatz_wielandt_bounds hn hA hv heig (x := fun _ => (1 : ℝ))
    (fun _ => zero_le_one) (k := ⟨0, hn⟩) zero_lt_one
  have hmul1 : ∀ i, mulVecR A (fun _ => (1 : ℝ)) i = ∑ j : Fin n, A i j := by
    intro i; unfold mulVecR; simp
  constructor
  · apply hlo
    intro i
    rw [mul_one, hmul1 i]
    exact Finset.inf'_le (f := fun i => ∑ j : Fin n, A i j) (Finset.mem_univ i)
  · apply hhi
    intro i
    rw [mul_one, hmul1 i]
    exact Finset.le_sup' (f := fun i => ∑ j : Fin n, A i j) (Finset.mem_univ i)

/-! ### Part 4: Geometric Simplicity, Wielandt Dominance, & Strict Spectral Gap -/

/-- **Real Geometric Simplicity (1-Dimensional Perron Eigenspace)**:
    Every real vector `y` satisfying `A *ᵥ y = ρ • y` is a scalar multiple of the
    positive Perron eigenvector `v`. -/
theorem perron_eigenspace_one_dim {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) {ρ : ℝ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (heig : ∀ i, mulVecR A v i = ρ * v i)
    {y : Fin n → ℝ} (hy : ∀ i, mulVecR A y i = ρ * y i) :
    ∃ t : ℝ, ∀ i, y i = t * v i := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i => y i / v i) hne
  let t : ℝ := y i₀ / v i₀
  let d : Fin n → ℝ := fun i => y i - t * v i
  have hd_nn : ∀ i, 0 ≤ d i := by
    intro i
    have hle : t ≤ y i / v i := hi₀_min i (Finset.mem_univ i)
    have hmul := (le_div_iff₀ (hv i)).mp hle
    dsimp only [d]; linarith
  have hd_zero_i₀ : d i₀ = 0 := by
    dsimp only [d, t]
    rw [div_mul_cancel₀ _ (ne_of_gt (hv i₀)), sub_self]
  have hd_eig : ∀ i, mulVecR A d i = ρ * d i := by
    intro i
    unfold mulVecR
    simp only [d, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin n, A i j * y j) = ρ * y i := hy i
    have h2 : (∑ j : Fin n, A i j * (t * v j)) = t * (ρ * v i) := by
      rw [← heig i]
      unfold mulVecR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, h2]; ring
  have hd_all_zero : ∀ k, d k = 0 := by
    intro k
    by_contra hne0
    have hk_pos : 0 < d k := lt_of_le_of_ne (hd_nn k) (Ne.symm hne0)
    have hAd_pos : 0 < mulVecR A d i₀ := mulVecR_pos_of_nonneg_exists_pos hA hd_nn hk_pos i₀
    rw [hd_eig i₀, hd_zero_i₀, mul_zero] at hAd_pos
    linarith
  exact ⟨t, fun i => by linarith [hd_all_zero i]⟩

/-- **Complex Geometric Simplicity**: Every complex vector `u : Fin n → ℂ` satisfying
    `mulVecC A u i = ρ * u i` is a complex scalar multiple of `v`. -/
theorem perron_complex_eigenspace_one_dim {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) {ρ : ℝ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (heig : ∀ i, mulVecR A v i = ρ * v i)
    {u : Fin n → ℂ} (hu : ∀ i, mulVecC A u i = (ρ : ℂ) * u i) :
    ∃ c : ℂ, ∀ i, u i = c * (v i : ℂ) := by
  have hre : ∀ i, mulVecR A (fun j => (u j).re) i = ρ * (u i).re := by
    intro i
    have h := congrArg Complex.re (hu i)
    simpa [mulVecC, mulVecR] using h
  have him : ∀ i, mulVecR A (fun j => (u j).im) i = ρ * (u i).im := by
    intro i
    have h := congrArg Complex.im (hu i)
    simpa [mulVecC, mulVecR] using h
  obtain ⟨t₁, ht₁⟩ := perron_eigenspace_one_dim hn hA hv heig hre
  obtain ⟨t₂, ht₂⟩ := perron_eigenspace_one_dim hn hA hv heig him
  refine ⟨⟨t₁, t₂⟩, fun i => ?_⟩
  apply Complex.ext
  · simp [ht₁ i]
  · simp [ht₂ i]

/-- **Wielandt Matrix Domination & Spectral Radius Bound**:
    For ANY complex matrix `B` dominated entrywise by `A` (`∀ i j, ‖B i j‖ ≤ A i j`),
    every complex eigenvalue `μ` of `B` (with nonzero eigenvector `u`) satisfies `‖μ‖ ≤ ρ`. -/
theorem wielandt_spectral_bound {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) {ρ : ℝ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (heig : ∀ i, mulVecR A v i = ρ * v i)
    {B : Fin n → Fin n → ℂ} (hBA : ∀ i j, ‖B i j‖ ≤ A i j)
    {μ : ℂ} {u : Fin n → ℂ} {k : Fin n} (huk : u k ≠ 0)
    (hBeig : ∀ i, (∑ j : Fin n, B i j * u j) = μ * u i) :
    ‖μ‖ ≤ ρ := by
  obtain ⟨hlo, _⟩ := collatz_wielandt_bounds hn hA hv heig (x := fun j => ‖u j‖)
    (fun j => norm_nonneg (u j)) (k := k) (norm_pos_iff.mpr huk)
  apply hlo
  intro i
  calc ‖μ‖ * ‖u i‖ = ‖μ * u i‖ := (norm_mul μ (u i)).symm
    _ = ‖∑ j : Fin n, B i j * u j‖ := by rw [← hBeig i]
    _ ≤ ∑ j : Fin n, ‖B i j * u j‖ := norm_sum_le Finset.univ _
    _ = ∑ j : Fin n, ‖B i j‖ * ‖u j‖ := by simp only [norm_mul]
    _ ≤ ∑ j : Fin n, A i j * ‖u j‖ :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hBA i j) (norm_nonneg (u j))

/-- **Complex Triangle-Equality Phase Alignment Lemma** (100% from scratch):
    If `‖∑ j, z j‖ = ∑ j, ‖z j‖` and `0 < ∑ j, ‖z j‖`, then there exists a unit complex
    number `c` (`‖c‖ = 1`) such that `z j = c * (‖z j‖ : ℂ)` for EVERY `j`. -/
private lemma complex_sum_norm_eq_implies_aligned {n : ℕ} {z : Fin n → ℂ}
    (heq : ‖∑ j : Fin n, z j‖ = ∑ j : Fin n, ‖z j‖)
    (hpos : 0 < ∑ j : Fin n, ‖z j‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ j : Fin n, z j = c * (‖z j‖ : ℂ) := by
  let S : ℂ := ∑ j : Fin n, z j
  let R : ℝ := ∑ j : Fin n, ‖z j‖
  have hSnorm : ‖S‖ = R := heq
  have hRpos : 0 < R := hpos
  let c : ℂ := S / (R : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    dsimp only [c]
    rw [norm_div, hSnorm, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRpos),
      div_self (ne_of_gt hRpos)]
  have hc_mul_star : c * star c = 1 := by
    change c * starRingEnd ℂ c = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
    norm_num
  have hstar_S : (star c * S).re = R := by
    have hS_eq : S = c * (R : ℂ) := by
      dsimp only [c]
      rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hRpos))]
    rw [hS_eq, ← mul_assoc, mul_comm (star c) c, hc_mul_star, one_mul, Complex.ofReal_re]
  have hre_le : ∀ j : Fin n, (star c * z j).re ≤ ‖z j‖ := by
    intro j
    calc (star c * z j).re ≤ ‖star c * z j‖ := Complex.re_le_norm _
      _ = ‖star c‖ * ‖z j‖ := norm_mul _ _
      _ = ‖c‖ * ‖z j‖ := by rw [norm_star]
      _ = ‖z j‖ := by rw [hc_norm, one_mul]
  have hsum_re : (∑ j : Fin n, (star c * z j).re) = ∑ j : Fin n, ‖z j‖ := by
    have h1 : (∑ j : Fin n, (star c * z j).re) = (star c * S).re := by
      dsimp only [S]
      rw [Finset.mul_sum, Complex.re_sum]
    rw [h1, hstar_S]
  have hre_eq : ∀ j : Fin n, (star c * z j).re = ‖z j‖ := by
    intro j
    by_contra hne
    have hlt : (star c * z j).re < ‖z j‖ := lt_of_le_of_ne (hre_le j) hne
    have hsum_lt : (∑ i : Fin n, (star c * z i).re) < ∑ i : Fin n, ‖z i‖ :=
      Finset.sum_lt_sum (fun i _ => hre_le i) ⟨j, Finset.mem_univ j, hlt⟩
    linarith
  refine ⟨c, hc_norm, fun j => ?_⟩
  have hnorm_w : ‖star c * z j‖ = ‖z j‖ := by
    rw [norm_mul, norm_star, hc_norm, one_mul]
  have him_zero : (star c * z j).im = 0 := by
    have hsq : (star c * z j).re ^ 2 + (star c * z j).im ^ 2 = ‖star c * z j‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hre_eq j, hnorm_w] at hsq
    have him2 : (star c * z j).im ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp him2
  have hw_eq : star c * z j = (‖z j‖ : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]; exact hre_eq j
    · rw [Complex.ofReal_im]; exact him_zero
  have hfinal := congrArg (fun x => c * x) hw_eq
  rw [← mul_assoc, hc_mul_star, one_mul] at hfinal
  exact hfinal

/-- **Perron's Strict Spectral Gap Theorem (1907)**:
    For every complex eigenvalue `μ` of a strictly positive matrix `A` (with nonzero
    eigenvector `u`), `‖μ‖ ≤ ρ`, AND if `‖μ‖ = ρ` then `μ = (ρ : ℂ)` (hence every other
    eigenvalue `μ ≠ (ρ : ℂ)` lies strictly inside the disk: `‖μ‖ < ρ`)! -/
theorem perron_strict_spectral_gap {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) {ρ : ℝ} {v : Fin n → ℝ}
    (_hρ : 0 < ρ) (hv : ∀ i, 0 < v i) (heig : ∀ i, mulVecR A v i = ρ * v i)
    {μ : ℂ} {u : Fin n → ℂ} {k : Fin n} (huk : u k ≠ 0)
    (hu : ∀ i, mulVecC A u i = μ * u i) :
    ‖μ‖ ≤ ρ ∧ (‖μ‖ = ρ → μ = (ρ : ℂ) ∧ ∃ c : ℂ, ∀ i, u i = c * (v i : ℂ)) := by
  have hle : ‖μ‖ ≤ ρ :=
    wielandt_spectral_bound hn hA hv heig (B := fun i j => (A i j : ℂ))
      (fun i j => by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hA i j))])
      huk hu
  refine ⟨hle, fun hnorm_eq => ?_⟩
  -- Obtain strictly positive left Perron eigenvector `w > 0`!
  obtain ⟨w, hw_pos, hw_eig⟩ := perron_left_eigenvector hn hA hv heig
  -- For EVERY `i`, `ρ * ‖u i‖ = ‖μ * u i‖ = ‖∑ j, A i j * u j‖ ≤ (A *ᵥ ‖u‖) i`!
  have htri : ∀ i, ρ * ‖u i‖ ≤ mulVecR A (fun j => ‖u j‖) i := by
    intro i
    calc ρ * ‖u i‖ = ‖μ‖ * ‖u i‖ := by rw [hnorm_eq]
      _ = ‖μ * u i‖ := (norm_mul μ (u i)).symm
      _ = ‖mulVecC A u i‖ := by rw [← hu i]
      _ ≤ ∑ j : Fin n, ‖(A i j : ℂ) * u j‖ := norm_sum_le Finset.univ _
      _ = mulVecR A (fun j => ‖u j‖) i := by
          unfold mulVecR
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hA i j))]
  -- Since `w > 0` and `∑ i, w i * (A *ᵥ ‖u‖) i = ρ * ∑ i, w i * ‖u i‖`, equality MUST hold for EVERY `i`!
  have hdot_eq : ∑ i : Fin n, w i * mulVecR A (fun j => ‖u j‖) i =
      ∑ i : Fin n, w i * (ρ * ‖u i‖) := by
    rw [dot_mulVecR_transpose]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw_eig j]; ring
  have htri_eq : ∀ i, mulVecR A (fun j => ‖u j‖) i = ρ * ‖u i‖ := by
    intro i
    by_contra hne
    have hlt : ρ * ‖u i‖ < mulVecR A (fun j => ‖u j‖) i := lt_of_le_of_ne (htri i) (Ne.symm hne)
    have hsum_lt : (∑ j : Fin n, w j * (ρ * ‖u j‖)) < ∑ j : Fin n, w j * mulVecR A (fun m => ‖u m‖) j :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (htri j) (le_of_lt (hw_pos j)))
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (hw_pos i)⟩
    linarith
  -- Apply phase alignment at index `k`!
  have hsum_norm_eq : ‖∑ j : Fin n, (A k j : ℂ) * u j‖ = ∑ j : Fin n, ‖(A k j : ℂ) * u j‖ := by
    have hL : ‖∑ j : Fin n, (A k j : ℂ) * u j‖ = ρ * ‖u k‖ := by
      change ‖mulVecC A u k‖ = ρ * ‖u k‖
      rw [hu k, norm_mul, hnorm_eq]
    have hR : ∑ j : Fin n, ‖(A k j : ℂ) * u j‖ = mulVecR A (fun j => ‖u j‖) k := by
      unfold mulVecR
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hA k j))]
    rw [hL, hR, htri_eq k]
  have hsum_pos : 0 < ∑ j : Fin n, ‖(A k j : ℂ) * u j‖ := by
    have hterm : 0 < ‖(A k k : ℂ) * u k‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hA k k))]
      exact mul_pos (hA k k) (norm_pos_iff.mpr huk)
    have hle' : ‖(A k k : ℂ) * u k‖ ≤ ∑ j : Fin n, ‖(A k j : ℂ) * u j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ k)
    linarith
  obtain ⟨c, hc_norm, halign⟩ := complex_sum_norm_eq_implies_aligned hsum_norm_eq hsum_pos
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
  have hu_aligned : ∀ j : Fin n, u j = c * (‖u j‖ : ℂ) := by
    intro j
    have hj := halign j
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hA k j)), Complex.ofReal_mul] at hj
    have hAkj : (A k j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hA k j))
    apply mul_left_cancel₀ hAkj
    calc (A k j : ℂ) * u j = c * ((A k j : ℂ) * (‖u j‖ : ℂ)) := hj
      _ = (A k j : ℂ) * (c * (‖u j‖ : ℂ)) := by ring
  -- Plug `u j = c * ‖u j‖` into `mulVecC A u k = μ * u k` to deduce `μ = ρ`!
  have hμ_eq : μ = (ρ : ℂ) := by
    have h1 := hu k
    have hL : mulVecC A u k = c * ((mulVecR A (fun j => ‖u j‖) k : ℝ) : ℂ) := by
      unfold mulVecC mulVecR
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hu_aligned j, Complex.ofReal_mul]; ring
    rw [hL, htri_eq k, Complex.ofReal_mul] at h1
    conv_rhs at h1 => rw [hu_aligned k]
    have huk_norm : (‖u k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr huk))
    have h2 : c * (‖u k‖ : ℂ) * (ρ : ℂ) = c * (‖u k‖ : ℂ) * μ := by
      linear_combination h1
    exact (mul_left_cancel₀ (mul_ne_zero hc_ne huk_norm) h2).symm
  refine ⟨hμ_eq, ?_⟩
  exact perron_complex_eigenspace_one_dim hn hA hv heig (fun i => by rw [hu i, hμ_eq])

end PerronFrobenius
