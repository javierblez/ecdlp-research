import Mathlib

/-!
# Birkhoff-von Neumann Doubly Stochastic Matrix Theorem (1946) & Spectral Radius Bound

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `birkhoff_von_neumann_theorem`: Every `n × n` real doubly stochastic matrix `A` is a convex
   combination of permutation matrices (`∃ w : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ w σ) ∧
   ∑ σ, w σ = 1 ∧ A = ∑ σ, w σ • permMatrix σ`), proved via Hall's Marriage Theorem and strong
   induction on the number of strictly positive entries of `A`.
2. `birkhoff_converse_convex_comb`: Conversely, every convex combination of permutation matrices
   is doubly stochastic (exact characterization of the Birkhoff polytope `B_n = conv(S_n)`).
3. `doubly_stochastic_eigenvalue_bound`: Every doubly stochastic matrix fixes the all-ones vector
   `1` (`A *ᵥ 1 = 1`), is an `ℓ∞`-contraction, and every real eigenvalue `λ` of `A` satisfies
   `|λ| ≤ 1` (Perron-Frobenius spectral radius bound for doubly stochastic matrices).
-/

namespace BirkhoffDoublyStochastic

open Finset Matrix

/-- The `n × n` real permutation matrix associated to `σ : Equiv.Perm (Fin n)`. -/
def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if σ i = j then (1 : ℝ) else 0

/-- Scaled doubly stochastic matrix: nonnegative entries with all row and column sums equal to `s`. -/
def IsScaledDoublyStochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = s) ∧ (∀ j, ∑ i, A i j = s)

/-- Doubly stochastic matrix: `IsScaledDoublyStochastic A 1`. -/
def IsDoublyStochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsScaledDoublyStochastic A 1

private lemma permMatrix_row_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ j : Fin n, permMatrix σ i j = 1 := by
  simp [permMatrix]

private lemma permMatrix_col_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i : Fin n, permMatrix σ i j = 1 := by
  have h : (∑ i : Fin n, permMatrix σ i j) = ∑ i : Fin n, if i = σ.symm j then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [permMatrix, Matrix.of_apply]
    by_cases h1 : σ i = j
    · have h2 : i = σ.symm j := (Equiv.eq_symm_apply σ).mpr h1
      simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
    · have h2 : i ≠ σ.symm j := fun heq => h1 ((Equiv.eq_symm_apply σ).mp heq)
      simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
  rw [h]
  simp

private lemma exists_positive_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (hs : 0 < s) (hA : IsScaledDoublyStochastic A s) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, 0 < A i (σ i) := by
  classical
  rcases hA with ⟨hnonneg, hrow, hcol⟩
  let t : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => 0 < A i j)
  have hHall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
    intro S
    let U : Finset (Fin n) := S.biUnion t
    have hrow_U : ∀ i ∈ S, ∑ j ∈ U, A i j = s := by
      intro i hi
      rw [← hrow i]
      refine Finset.sum_subset (Finset.subset_univ U) ?_
      intro j _ hjU
      have hnot_pos : ¬ (0 < A i j) := by
        intro hpos
        apply hjU
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩⟩
      linarith [hnonneg i j]
    have hineq : s * (S.card : ℝ) ≤ s * (U.card : ℝ) := by
      calc
        s * (S.card : ℝ) = ∑ _i ∈ S, s := by simp [mul_comm]
        _ = ∑ i ∈ S, ∑ j ∈ U, A i j := Finset.sum_congr rfl fun i hi => (hrow_U i hi).symm
        _ = ∑ j ∈ U, ∑ i ∈ S, A i j := Finset.sum_comm
        _ ≤ ∑ j ∈ U, ∑ i : Fin n, A i j := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact Finset.sum_le_univ_sum_of_nonneg (fun i => hnonneg i j)
        _ = ∑ _j ∈ U, s := Finset.sum_congr rfl fun j _ => hcol j
        _ = s * (U.card : ℝ) := by simp [mul_comm]
    have hcardR : (S.card : ℝ) ≤ (U.card : ℝ) := le_of_mul_le_mul_left hineq hs
    exact_mod_cast hcardR
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, fun i => ?_⟩
  have hm : f i ∈ t i := hf_mem i
  exact (Finset.mem_filter.mp hm).2

private lemma birkhoff_scaled {n : ℕ} :
    ∀ (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ),
      0 ≤ s → IsScaledDoublyStochastic A s →
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => 0 < A p.1 p.2)).card = k →
      ∃ w : Equiv.Perm (Fin n) → ℝ,
        (∀ σ, 0 ≤ w σ) ∧ (∑ σ : Equiv.Perm (Fin n), w σ = s) ∧
        A = ∑ σ : Equiv.Perm (Fin n), w σ • permMatrix σ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A s hs hA hcard
    classical
    by_cases hn : n = 0
    · subst hn
      refine ⟨fun _ => s, fun _ => hs, ?_, ?_⟩
      · simp
      · ext i; exact Fin.elim0 i
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      by_cases hs0 : s = 0
      · subst hs0
        refine ⟨fun _ => 0, fun _ => le_rfl, by simp, ?_⟩
        ext i j
        simp only [zero_smul, Finset.sum_const_zero, Matrix.zero_apply]
        have hsum0 : ∑ j' : Fin n, A i j' = 0 := hA.2.1 i
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hA.1 i j')).mp hsum0
        exact hall0 j (Finset.mem_univ j)
      · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        obtain ⟨σ, hσ_pos⟩ := exists_positive_perm A s hs_pos hA
        have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
        obtain ⟨i₀, _, hi₀_min⟩ :=
          Finset.exists_min_image (Finset.univ : Finset (Fin n)) (fun i => A i (σ i)) huniv_ne
        set c : ℝ := A i₀ (σ i₀)
        have hc_pos : 0 < c := hσ_pos i₀
        have hc_le_s : c ≤ s := by
          rw [← hA.2.1 i₀]
          exact Finset.single_le_sum (fun j _ => hA.1 i₀ j) (Finset.mem_univ (σ i₀))
        let A' : Matrix (Fin n) (Fin n) ℝ := A - c • permMatrix σ
        have hA'_sds : IsScaledDoublyStochastic A' (s - c) := by
          refine ⟨?_, ?_, ?_⟩
          · intro i j
            simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix, Matrix.of_apply]
            split_ifs with h
            · subst h
              have hle : c ≤ A i (σ i) := hi₀_min i (Finset.mem_univ i)
              linarith
            · linarith [hA.1 i j]
          · intro i
            simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.sum_sub_distrib, ← Finset.mul_sum, permMatrix_row_sum, mul_one, hA.2.1 i]
          · intro j
            simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.sum_sub_distrib, ← Finset.mul_sum, permMatrix_col_sum, mul_one, hA.2.2 j]
        let posA := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => 0 < A p.1 p.2)
        let posA' := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => 0 < A' p.1 p.2)
        have hsub : posA' ⊂ posA := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(i₀, σ i₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_pos⟩, ?_⟩
            intro hmem
            have hpos := (Finset.mem_filter.mp hmem).2
            simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix,
              Matrix.of_apply, ↓reduceIte, mul_one, c] at hpos
            linarith
          · intro p hp
            have hpos := (Finset.mem_filter.mp hp).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix,
              Matrix.of_apply] at hpos
            split_ifs at hpos
            · linarith
            · linarith
        have hlt : posA'.card < k := by
          rw [← hcard]
          exact Finset.card_lt_card hsub
        obtain ⟨w', hw'_nonneg, hw'_sum, hw'_eq⟩ :=
          ih posA'.card hlt A' (s - c) (sub_nonneg.mpr hc_le_s) hA'_sds rfl
        let w : Equiv.Perm (Fin n) → ℝ := fun τ => w' τ + if τ = σ then c else 0
        refine ⟨w, ?_, ?_, ?_⟩
        · intro τ
          dsimp only [w]
          split_ifs
          · linarith [hw'_nonneg τ]
          · linarith [hw'_nonneg τ]
        · dsimp only [w]
          rw [Finset.sum_add_distrib, hw'_sum]
          simp
        · calc
            A = A' + c • permMatrix σ := by simp [A']
            _ = (∑ τ : Equiv.Perm (Fin n), w' τ • permMatrix τ) + c • permMatrix σ := by rw [hw'_eq]
            _ = (∑ τ : Equiv.Perm (Fin n), w' τ • permMatrix τ) +
                  ∑ τ : Equiv.Perm (Fin n), (if τ = σ then c else 0) • permMatrix τ := by
                    congr 1
                    simp
            _ = ∑ τ : Equiv.Perm (Fin n), w τ • permMatrix τ := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun τ _ => ?_
                  dsimp only [w]
                  rw [add_smul]

/-- **Birkhoff-von Neumann Theorem (1946)**:
    Every `n × n` real doubly stochastic matrix `A` is a convex combination of permutation matrices. -/
theorem birkhoff_von_neumann_theorem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsDoublyStochastic A) :
    ∃ w : Equiv.Perm (Fin n) → ℝ,
      (∀ σ, 0 ≤ w σ) ∧ (∑ σ : Equiv.Perm (Fin n), w σ = 1) ∧
      A = ∑ σ : Equiv.Perm (Fin n), w σ • permMatrix σ :=
  birkhoff_scaled _ A 1 zero_le_one hA rfl

/-- **Converse Characterization of the Birkhoff Polytope**:
    Every convex combination of permutation matrices is doubly stochastic. -/
theorem birkhoff_converse_convex_comb {n : ℕ} (w : Equiv.Perm (Fin n) → ℝ)
    (hw_nonneg : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ : Equiv.Perm (Fin n), w σ = 1) :
    IsDoublyStochastic (∑ σ : Equiv.Perm (Fin n), w σ • permMatrix σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [Matrix.sum_apply]
    refine Finset.sum_nonneg fun σ _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, permMatrix, Matrix.of_apply]
    split_ifs
    · linarith [hw_nonneg σ]
    · simp
  · intro i
    have h : (∑ j : Fin n, (∑ σ : Equiv.Perm (Fin n), w σ • permMatrix σ) i j) =
        ∑ σ : Equiv.Perm (Fin n), w σ * (∑ j : Fin n, permMatrix σ i j) := by
      simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [h]
    simp only [permMatrix_row_sum, mul_one, hw_sum]
  · intro j
    have h : (∑ i : Fin n, (∑ σ : Equiv.Perm (Fin n), w σ • permMatrix σ) i j) =
        ∑ σ : Equiv.Perm (Fin n), w σ * (∑ i : Fin n, permMatrix σ i j) := by
      simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [h]
    simp only [permMatrix_col_sum, mul_one, hw_sum]

/-- **Perron-Frobenius Spectral Radius & Contraction Bound for Doubly Stochastic Matrices**:
    Every doubly stochastic matrix fixes the all-ones vector `1`, contracts `ℓ∞`, and every real
    eigenvalue `λ` (with nonzero eigenvector `v`) satisfies `|λ| ≤ 1`. -/
theorem doubly_stochastic_eigenvalue_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsDoublyStochastic A) :
    (A.mulVec (fun _ => (1 : ℝ)) = fun _ => 1) ∧
    (∀ (v : Fin n → ℝ) (M : ℝ), (∀ j, |v j| ≤ M) → ∀ i, |A.mulVec v i| ≤ M) ∧
    (∀ (lam : ℝ) (v : Fin n → ℝ), v ≠ 0 → A.mulVec v = lam • v → |lam| ≤ 1) := by
  have hfix : A.mulVec (fun _ => (1 : ℝ)) = fun _ => 1 := by
    ext i
    simp [Matrix.mulVec, dotProduct, hA.2.1 i]
  have hcontr : ∀ (v : Fin n → ℝ) (M : ℝ), (∀ j, |v j| ≤ M) → ∀ i, |A.mulVec v i| ≤ M := by
    intro v M hvM i
    simp only [Matrix.mulVec, dotProduct]
    calc
      |∑ j : Fin n, A i j * v j|
          ≤ ∑ j : Fin n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, A i j * |v j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hA.1 i j)]
      _ ≤ ∑ j : Fin n, A i j * M := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hvM j) (hA.1 i j)
      _ = (∑ j : Fin n, A i j) * M := by rw [← Finset.sum_mul]
      _ = M := by rw [hA.2.1 i, one_mul]
  refine ⟨hfix, hcontr, ?_⟩
  intro lam v hv_ne heig
  have hex_nz : ∃ j : Fin n, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  obtain ⟨j₀, hj₀_ne⟩ := hex_nz
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun j => |v j|) huniv_ne
  have hmax_pos : 0 < |v i_max| :=
    lt_of_lt_of_le (abs_pos.mpr hj₀_ne) (hi_max j₀ (Finset.mem_univ j₀))
  have hbound : |A.mulVec v i_max| ≤ |v i_max| := hcontr v |v i_max| (fun j => hi_max j (Finset.mem_univ j)) i_max
  have heval : A.mulVec v i_max = lam * v i_max := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun heig i_max
  rw [heval, abs_mul] at hbound
  nlinarith

end BirkhoffDoublyStochastic
