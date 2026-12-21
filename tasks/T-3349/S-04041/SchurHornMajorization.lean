import Mathlib

/-!
# The Hardy–Littlewood–Pólya Theorem (1929), Schur's Theorem (1923), & Horn's Converse Theorem (1954)

A 100%-from-scratch Lean 4 + Mathlib formalization of eigenvalue–diagonal majorization and
orthostochastic / doubly stochastic matrices:

1. **Subset-Sum Majorization (`Majorizes a b`)** & **Equivalence with Sorted Partial Sums**:
   `a ≺ b` iff `∑ i, a i = ∑ i, b i` and every `k`-subset sum of `a` is bounded above by some
   `k`-subset sum of `b`; proved equivalent to sorted descending partial-sum majorization.
2. **Hardy–Littlewood–Pólya Forward Theorem (1929)** (`doublyStochastic_majorizes`):
   Every doubly stochastic matrix `M` satisfies `M *ᵥ b ≺ b`.
3. **Schur's Diagonal–Eigenvalue Majorization Theorem (1923)** (`schur_orthogonal_majorizes`,
   `schur_hermitian_majorizes`):
   For every orthogonal matrix `Q` (`Qᵀ * Q = 1`, `Q * Qᵀ = 1`) and spectrum `λ`, the diagonal of
   `Q * diagonal λ * Qᵀ` is majorized by `λ`; consequently, the diagonal of ANY real symmetric
   matrix `A` is majorized by its eigenvalues `A.eigenvalues`.
4. **Chan–Li / Horn Givens-Rotation Induction & Horn's Converse Theorem (1954)**
   (`horn_converse_theorem`):
   If `a ≺ b` in `ℝ^n`, there exists an explicit orthogonal matrix `Q` (`Qᵀ * Q = 1 ∧ Q * Qᵀ = 1`)
   such that `(Q * diagonal b * Qᵀ) i i = a i` for all `i : Fin n` — hence a real symmetric matrix
   with prescribed diagonal `a` and prescribed eigenvalues `b`!
5. **Hardy–Littlewood–Pólya Converse Theorem (1929)** (`hardy_littlewood_polya_converse`):
   Immediate corollary: `a ≺ b` iff `a = M *ᵥ b` for some doubly stochastic (indeed orthostochastic!)
   matrix `M`.
-/

noncomputable section

namespace SchurHornMajorization

open Matrix

/-! ## Section 1: Majorization & Doubly Stochastic Matrices -/

/-- Subset-sum definition of majorization `a ≺ b` on `Fin n → ℝ`:
    equal total sums, and every `k`-subset sum of `a` is bounded above by some `k`-subset sum of `b`. -/
def Majorizes {n : ℕ} (a b : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, a i = ∑ i : Fin n, b i) ∧
  ∀ S : Finset (Fin n), ∃ T : Finset (Fin n), T.card = S.card ∧ ∑ i ∈ S, a i ≤ ∑ j ∈ T, b j

/-- A real `n × n` matrix `M` is doubly stochastic iff all entries are nonnegative and every row
    and column sums to `1`. -/
def IsDoublyStochastic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j : Fin n, M i j = 1) ∧ (∀ j, ∑ i : Fin n, M i j = 1)

/-- A real `n × n` matrix `Q` is orthogonal iff `Qᵀ * Q = 1` and `Q * Qᵀ = 1`. -/
def IsOrthogonal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ Q * Qᵀ = 1

lemma Majorizes.refl {n : ℕ} (a : Fin n → ℝ) : Majorizes a a :=
  ⟨rfl, fun S => ⟨S, rfl, le_rfl⟩⟩

lemma Majorizes.trans {n : ℕ} {a b c : Fin n → ℝ} (hab : Majorizes a b) (hbc : Majorizes b c) :
    Majorizes a c := by
  refine ⟨hab.1.trans hbc.1, fun S => ?_⟩
  obtain ⟨T, hTcard, hST⟩ := hab.2 S
  obtain ⟨U, hUcard, hTU⟩ := hbc.2 T
  exact ⟨U, hUcard.trans hTcard, le_trans hST hTU⟩

lemma Majorizes.comp_equiv {n : ℕ} {a b : Fin n → ℝ} (hab : Majorizes a b)
    (σ τ : Equiv.Perm (Fin n)) : Majorizes (a ∘ σ) (b ∘ τ) := by
  refine ⟨?_, fun S => ?_⟩
  · simp only [Function.comp_apply]; rw [Equiv.sum_comp σ a, Equiv.sum_comp τ b]; exact hab.1
  · obtain ⟨T, hTcard, hST⟩ := hab.2 (S.map σ.toEmbedding)
    refine ⟨T.map τ.symm.toEmbedding, by simp [hTcard], ?_⟩
    rw [Finset.sum_map] at hST
    rw [Finset.sum_map]
    simpa [Function.comp_apply] using hST

/-- Every `k`-element top-sum subset exists for `b : Fin n → ℝ`: there exists `T` of size `k`
    such that every element of `T` has `b`-value `≥` every element outside `T`. -/
lemma exists_top_subset {n : ℕ} (b : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    ∃ T : Finset (Fin n), T.card = k ∧ ∀ i ∈ T, ∀ j ∉ T, b j ≤ b i := by
  induction k with
  | zero => exact ⟨∅, rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | succ k ih =>
    obtain ⟨T, hTcard, hTtop⟩ := ih (by omega)
    have hcomp_ne : (Finset.univ \ T).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTcard]
      omega
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.univ \ T) b hcomp_ne
    have hm_notT : m ∉ T := (Finset.mem_sdiff.mp hm_mem).2
    refine ⟨insert m T, by rw [Finset.card_insert_of_notMem hm_notT, hTcard], ?_⟩
    intro i hi j hj
    have hj_notT : j ∉ T := fun h => hj (Finset.mem_insert_of_mem h)
    have hj_mem : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_notT⟩
    rcases Finset.mem_insert.mp hi with rfl | hiT
    · exact hm_max j hj_mem
    · exact hTtop i hiT j hj_notT

/-- **Hardy–Littlewood–Pólya Forward Theorem (1929) (100% from scratch)**:
    If `M` is doubly stochastic, then `M *ᵥ b` is majorized by `b`. -/
theorem doublyStochastic_majorizes {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsDoublyStochastic M) (b : Fin n → ℝ) :
    Majorizes (M *ᵥ b) b := by
  refine ⟨?_, fun S => ?_⟩
  · -- Total sum preservation: `∑ i, ∑ j, M i j * b j = ∑ j, (∑ i, M i j) * b j = ∑ j, b j`!
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hM.2.2 j, one_mul]
  · -- Subset-sum domination via `exists_top_subset`!
    have hk : S.card ≤ n := by simpa using Finset.card_le_univ S
    obtain ⟨T, hTcard, hTtop⟩ := exists_top_subset b S.card hk
    refine ⟨T, hTcard, ?_⟩
    by_cases hT0 : T = ∅
    · subst hT0
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (by rw [← hTcard, Finset.card_empty])
      subst hS0; simp
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT0
      obtain ⟨j₀, hj₀T, hj₀_min⟩ := Finset.exists_min_image T b hTne
      set t : ℝ := b j₀
      let c : Fin n → ℝ := fun j => ∑ i ∈ S, M i j
      have hc_nn : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg fun i _ => hM.1 i j
      have hc_le1 : ∀ j, c j ≤ 1 := fun j => by
        calc c j ≤ ∑ i : Fin n, M i j :=
              Finset.sum_le_univ_sum_of_nonneg fun i => hM.1 i j
          _ = 1 := hM.2.2 j
      have hc_sum : ∑ j : Fin n, c j = (S.card : ℝ) := by
        dsimp only [c]
        rw [Finset.sum_comm]
        simp_rw [hM.2.1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hlhs : ∑ i ∈ S, (M *ᵥ b) i = ∑ j : Fin n, c j * b j := by
        simp only [mulVec, dotProduct, c]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      rw [hlhs]
      -- Identity: `(∑ j, c j * b j) - (∑ j ∈ T, b j) = ∑ j ∉ T, c j * (b j - t) - ∑ j ∈ T, (1 - c j) * (b j - t) ≤ 0`!
      have hsplit_all : ∀ f : Fin n → ℝ, ∑ j : Fin n, f j = (∑ j ∈ T, f j) + ∑ j ∈ Finset.univ \ T, f j := fun f => by
        rw [← Finset.sum_union (Finset.disjoint_sdiff)]
        congr 1; ext j; simp
      have h1 : ∑ j ∈ T, (1 - c j) * (b j - t) ≥ 0 :=
        Finset.sum_nonneg fun j hj => mul_nonneg (by linarith [hc_le1 j]) (by linarith [hj₀_min j hj])
      have h2 : ∑ j ∈ Finset.univ \ T, c j * (b j - t) ≤ 0 :=
        Finset.sum_nonpos fun j hj =>
          mul_nonpos_of_nonneg_of_nonpos (hc_nn j) (by linarith [hTtop j₀ hj₀T j (Finset.mem_sdiff.mp hj).2])
      have hident : (∑ j : Fin n, c j * b j) - (∑ j ∈ T, b j) =
          (∑ j ∈ Finset.univ \ T, c j * (b j - t)) - (∑ j ∈ T, (1 - c j) * (b j - t)) := by
        have hct : ∑ j : Fin n, c j * t = ∑ j ∈ T, t := by
          rw [← Finset.sum_mul, hc_sum, Finset.sum_const, nsmul_eq_mul, hTcard]
        rw [hsplit_all (fun j => c j * b j)]
        have hct' := hct
        rw [hsplit_all (fun j => c j * t)] at hct'
        have hexp1 : ∑ j ∈ Finset.univ \ T, c j * (b j - t) =
            (∑ j ∈ Finset.univ \ T, c j * b j) - (∑ j ∈ Finset.univ \ T, c j * t) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        have hexp2 : ∑ j ∈ T, (1 - c j) * (b j - t) =
            (∑ j ∈ T, b j) - (∑ j ∈ T, c j * b j) - (∑ j ∈ T, t) + (∑ j ∈ T, c j * t) := by
          have : ∑ j ∈ T, (1 - c j) * (b j - t) =
              ∑ j ∈ T, ((b j - c j * b j - t) + c j * t) := Finset.sum_congr rfl fun j _ => by ring
          rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        rw [hexp1, hexp2]; linarith
      linarith

/-! ## Section 2: Schur's Diagonal–Eigenvalue Majorization Theorem (1923) -/

/-- The Hadamard square `M i j = (Q i j)^2` of an orthogonal matrix `Q` is doubly stochastic. -/
lemma orthostochastic_isDoublyStochastic {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonal Q) :
    IsDoublyStochastic (Matrix.of fun i j => (Q i j) ^ 2) := by
  refine ⟨fun i j => sq_nonneg _, fun i => ?_, fun j => ?_⟩
  · have h := congrFun (congrFun hQ.2 i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    simpa [sq] using h
  · have h := congrFun (congrFun hQ.1 j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    simpa [sq] using h

/-- **Schur's Diagonal–Eigenvalue Majorization Theorem (1923) (Orthogonal Conjugation Form)**:
    For every orthogonal `n × n` real matrix `Q` and vector `λ : Fin n → ℝ`, the diagonal of
    `Q * diagonal λ * Qᵀ` is majorized by `λ`. -/
theorem schur_orthogonal_majorizes {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonal Q) (lam : Fin n → ℝ) :
    Majorizes (fun i => (Q * Matrix.diagonal lam * Qᵀ) i i) lam := by
  have hdiag_eq : (fun i => (Q * Matrix.diagonal lam * Qᵀ) i i) =
      (Matrix.of fun i j => (Q i j) ^ 2) *ᵥ lam := by
    funext i
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mulVec, dotProduct, Matrix.of_apply]
    have h1 : ∀ x : Fin n, (∑ y : Fin n, Q i y * (if y = x then lam y else 0)) = Q i x * lam x := fun x => by
      have : ∀ y : Fin n, Q i y * (if y = x then lam y else 0) = if y = x then Q i y * lam y else 0 :=
        fun y => by split_ifs <;> ring
      simp_rw [this]; simp
    simp_rw [h1]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hdiag_eq]
  exact doublyStochastic_majorizes (orthostochastic_isDoublyStochastic hQ) lam

/-- **Schur's Theorem for Real Symmetric Matrices (1923)**:
    For every real symmetric matrix `A : Matrix (Fin n) (Fin n) ℝ` (`A.IsHermitian`), its diagonal
    `fun i => A i i` is majorized by its eigenvalue vector `A.eigenvalues`. -/
theorem schur_hermitian_majorizes {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    Majorizes (fun i => A i i) hA.eigenvalues := by
  let Q : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hQ_orth : IsOrthogonal Q := by
    have h1 := mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    have h2 := mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    exact ⟨by simpa [Q, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h1,
           by simpa [Q, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h2⟩
  have hspec := hA.spectral_theorem
  have hA_eq : A = Q * Matrix.diagonal hA.eigenvalues * Qᵀ := by
    have h1 : A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
        star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := hspec
    simpa [Q, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h1
  have hdiag : (fun i => A i i) = (fun i => (Q * Matrix.diagonal hA.eigenvalues * Qᵀ) i i) := by
    funext i; conv_lhs => rw [hA_eq]
  rw [hdiag]
  exact schur_orthogonal_majorizes hQ_orth hA.eigenvalues

/-! ## Section 3: Horn's Converse Theorem (1954) & Hardy–Littlewood–Pólya Converse (1929) -/

/-- Helper: every vector `v : Fin n → ℝ` admits a permutation `σ` making `v ∘ σ` antitone (sorted descending). -/
lemma exists_perm_antitone {n : ℕ} (v : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (v ∘ σ) := by
  let τ : Equiv.Perm (Fin n) := Tuple.sort (fun i => OrderDual.toDual (v i))
  refine ⟨τ, fun i j hij => ?_⟩
  exact Tuple.monotone_sort (fun i => OrderDual.toDual (v i)) hij

private lemma card_filter_lt {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.1 < r)).card = r := by
  have hbij : Finset.univ.filter (fun i : Fin n => i.1 < r) =
      (Finset.range r).attach.image (fun ⟨k, hk⟩ => ⟨k, by have := Finset.mem_range.mp hk; omega⟩) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hi => ⟨i.1, hi, Fin.ext rfl⟩, fun ⟨k, hk, heq⟩ => by rw [← heq]; exact hk⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

private lemma sum_erase_two {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (f : Fin n → ℝ) :
    ∑ x : Fin n, f x = f p + f q + ∑ x ∈ (Finset.univ.erase p).erase q, f x := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p),
    ← Finset.add_sum_erase (Finset.univ.erase p) f (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
  ring

private lemma sum_split_succAbove {n : ℕ} (k : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    ∑ x : Fin (n + 1), f x = f k + ∑ t : Fin n, f (k.succAbove t) := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)]
  congr 1; symm
  refine Finset.sum_bij (fun (t : Fin n) _ => k.succAbove t)
    (fun t _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne k t, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Fin.succAbove_right_injective h)
    (fun x hx => by
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hx).1
      exact ⟨t, Finset.mem_univ t, rfl⟩)
    (fun _ _ => rfl)

/-- For antitone `b : Fin n → ℝ`, the first `k` entries achieve the maximum `k`-subset sum! -/
lemma sum_le_sum_init_of_antitone {n : ℕ} {b : Fin n → ℝ} (hb : Antitone b)
    (T : Finset (Fin n)) :
    ∑ j ∈ T, b j ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < T.card), b i := by
  let I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < T.card)
  have hIcard : I.card = T.card := card_filter_lt (by simpa using Finset.card_le_univ T)
  -- Split into common elements `I ∩ T`, excess in `I \ T`, and excess in `T \ I`!
  have hcard_eq : (T \ I).card = (I \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T I
    have h2 := Finset.card_sdiff_add_card_inter I T
    rw [Finset.inter_comm] at h2
    omega
  by_cases hTI : T \ I = ∅
  · have hsub : T ⊆ I := Finset.sdiff_eq_empty_iff_subset.mp hTI
    have heq : T = I := Finset.eq_of_subset_of_card_le hsub (le_of_eq hIcard)
    exact le_of_eq (Finset.sum_congr heq fun _ _ => rfl)
  · have hTI_ne : (T \ I).Nonempty := Finset.nonempty_iff_ne_empty.mpr hTI
    have hIT_ne : (I \ T).Nonempty := Finset.card_pos.mp (by rw [← hcard_eq]; exact hTI_ne.card_pos)
    -- Every `j ∈ T \ I` has `j.1 ≥ T.card`, while every `i ∈ I \ T` has `i.1 < T.card`, so `b j ≤ b i`!
    obtain ⟨i₀, hi₀, hi₀_min⟩ := Finset.exists_min_image (I \ T) b hIT_ne
    have hle_t : ∀ j ∈ T \ I, b j ≤ b i₀ := fun j hj => by
      have hj_ge : T.card ≤ j.1 := by
        have hnot : j ∉ I := (Finset.mem_sdiff.mp hj).2
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
      have hi_lt : i₀.1 < T.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi₀).1).2
      exact hb (show i₀ ≤ j from le_of_lt (by change i₀.1 < j.1; omega))
    have hsum1 : ∑ j ∈ T \ I, b j ≤ (T \ I).card * b i₀ := by
      calc ∑ j ∈ T \ I, b j ≤ ∑ _j ∈ T \ I, b i₀ := Finset.sum_le_sum hle_t
        _ = (T \ I).card * b i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : (I \ T).card * b i₀ ≤ ∑ i ∈ I \ T, b i := by
      calc (I \ T).card * b i₀ = ∑ _i ∈ I \ T, b i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ I \ T, b i := Finset.sum_le_sum hi₀_min
    have hdisjT : Disjoint (T \ I) (T ∩ I) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hdisjI : Disjoint (I \ T) (I ∩ T) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hsplitT : ∑ j ∈ T, b j = (∑ j ∈ T ∩ I, b j) + ∑ j ∈ T \ I, b j := by
      rw [add_comm, ← Finset.sum_union hdisjT, Finset.sdiff_union_inter]
    have hsplitI : ∑ i ∈ I, b i = (∑ i ∈ T ∩ I, b i) + ∑ i ∈ I \ T, b i := by
      rw [Finset.inter_comm, add_comm, ← Finset.sum_union hdisjI, Finset.sdiff_union_inter]
    rw [hsplitT, hsplitI]
    have hcast : ((T \ I).card : ℝ) = ((I \ T).card : ℝ) := congrArg Nat.cast hcard_eq
    rw [hcast] at hsum1
    linarith

/-- Orthogonal matrix product preserves orthogonality. -/
lemma IsOrthogonal.mul {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsOrthogonal P) (hQ : IsOrthogonal Q) : IsOrthogonal (P * Q) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, hP.1, Matrix.one_mul, hQ.1]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ.2, Matrix.one_mul, hP.2]

/-- Permutation matrix `permMat σ` (`(permMat σ) i j = if σ i = j then 1 else 0`) is orthogonal. -/
private def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

private lemma permMat_isOrthogonal {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsOrthogonal (permMat σ) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [permMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have : ∑ x : Fin n, (if σ x = i then (1 : ℝ) else 0) * (if σ x = j then 1 else 0) =
        ∑ x : Fin n, if x = σ.symm i then (if i = j then (1 : ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = σ.symm i
      · subst hx; simp
      · have hne : σ x ≠ i := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
        simp [hx, hne]
    rw [this, Finset.sum_ite_eq']; simp
  · ext i j
    simp only [permMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have : ∑ x : Fin n, (if σ i = x then (1 : ℝ) else 0) * (if σ j = x then 1 else 0) =
        ∑ x : Fin n, if x = σ i then (if i = j then (1 : ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = σ i
      · subst hx
        by_cases hij : i = j
        · subst hij; simp
        · have hne : σ j ≠ σ i := fun h => hij (σ.injective h).symm
          simp [hij, hne]
      · have hne : σ i ≠ x := Ne.symm hx
        simp [hx, hne]
    rw [this, Finset.sum_ite_eq']; simp

private lemma permMat_conj_entry {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    (permMat σ * X * (permMat σ)ᵀ) i j = X (σ i) (σ j) := by
  simp only [permMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have h1 : ∀ x : Fin n, (∑ y : Fin n, (if σ i = y then (1 : ℝ) else 0) * X y x) = X (σ i) x := fun x => by
    have : ∀ y : Fin n, (if σ i = y then (1 : ℝ) else 0) * X y x =
        if y = σ i then X (σ i) x else 0 := fun y => by
      by_cases hy : y = σ i; · subst hy; simp
      · simp [hy, Ne.symm hy]
    simp_rw [this]; simp
  simp_rw [h1]
  have h2 : ∀ x : Fin n, X (σ i) x * (if σ j = x then (1 : ℝ) else 0) =
      if x = σ j then X (σ i) (σ j) else 0 := fun x => by
    by_cases hx : x = σ j; · subst hx; simp
    · simp [hx, Ne.symm hx]
  simp_rw [h2]; simp

private lemma permMat_conj_diagonal {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n → ℝ) :
    permMat σ * Matrix.diagonal b * (permMat σ)ᵀ = Matrix.diagonal (b ∘ σ) := by
  ext r s
  rw [permMat_conj_entry, Matrix.diagonal_apply, Matrix.diagonal_apply, Function.comp_apply]
  exact if_congr σ.injective.eq_iff rfl rfl

/-- Elementary 2×2 Givens orthogonal rotation in coordinates `(p, q)` (`p ≠ q`) with `c^2 + s^2 = 1`. -/
private def givensMat {n : ℕ} (p q : Fin n) (c s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = p then (if j = p then c else if j = q then s else 0)
    else if i = q then (if j = p then -s else if j = q then c else 0)
    else if i = j then 1 else 0

private lemma givensMat_isOrthogonal {n : ℕ} {p q : Fin n} (hpq : p ≠ q) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    IsOrthogonal (givensMat p q c s) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [givensMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [sum_erase_two hpq]
    have hrest : ∑ x ∈ (Finset.univ.erase p).erase q,
        (if x = p then if i = p then c else if i = q then s else 0
         else if x = q then if i = p then -s else if i = q then c else 0
         else if x = i then 1 else 0) *
        (if x = p then if j = p then c else if j = q then s else 0
         else if x = q then if j = p then -s else if j = q then c else 0
         else if x = j then 1 else 0) =
        if i ≠ p ∧ i ≠ q ∧ i = j then 1 else 0 := by
      have hterm : ∀ x ∈ (Finset.univ.erase p).erase q,
          (if x = p then if i = p then c else if i = q then s else 0
           else if x = q then if i = p then -s else if i = q then c else 0
           else if x = i then 1 else 0) *
          (if x = p then if j = p then c else if j = q then s else 0
           else if x = q then if j = p then -s else if j = q then c else 0
           else if x = j then 1 else 0) =
          if x = i then (if i = j then 1 else 0) else 0 := fun x hx => by
        have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
        have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp only [hxp, hxq, ↓reduceIte]
        by_cases hxi : x = i
        · subst hxi; by_cases hij : x = j <;> simp [hij]
        · simp [hxi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hip : i = p
      · simp [hip]
      · by_cases hiq : i = q
        · simp [hiq]
        · have hi_mem : i ∈ (Finset.univ.erase p).erase q :=
            Finset.mem_erase.mpr ⟨hiq, Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩⟩
          simp [hi_mem, hip, hiq]
    rw [hrest]
    by_cases hip : i = p <;> by_cases hjp : j = p <;> by_cases hiq : i = q <;> by_cases hjq : j = q
    all_goals try (subst_vars; exact (hpq rfl).elim)
    all_goals simp only [hip, hjp, hiq, hjq, hpq, hpq.symm, ↓reduceIte, ne_eq, not_true_eq_false,
      not_false_eq_true, false_and, true_and]
    all_goals try simp [Ne.symm hjp]
    all_goals try simp [Ne.symm hjq]
    all_goals nlinarith
  · ext i j
    simp only [givensMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [sum_erase_two hpq]
    have hrest : ∑ x ∈ (Finset.univ.erase p).erase q,
        (if i = p then if x = p then c else if x = q then s else 0
         else if i = q then if x = p then -s else if x = q then c else 0
         else if i = x then 1 else 0) *
        (if j = p then if x = p then c else if x = q then s else 0
         else if j = q then if x = p then -s else if x = q then c else 0
         else if j = x then 1 else 0) =
        if i ≠ p ∧ i ≠ q ∧ i = j then 1 else 0 := by
      have hterm : ∀ x ∈ (Finset.univ.erase p).erase q,
          (if i = p then if x = p then c else if x = q then s else 0
           else if i = q then if x = p then -s else if x = q then c else 0
           else if i = x then 1 else 0) *
          (if j = p then if x = p then c else if x = q then s else 0
           else if j = q then if x = p then -s else if x = q then c else 0
           else if j = x then 1 else 0) =
          if x = i then (if i ≠ p ∧ i ≠ q ∧ i = j then 1 else 0) else 0 := fun x hx => by
        have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
        have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp only [hxp, hxq, ↓reduceIte]
        by_cases hip : i = p
        · simp [hip]
        · by_cases hiq : i = q
          · simp [hiq]
          · by_cases hxi : x = i
            · subst hxi
              by_cases hjp : j = p
              · simp [hip, hiq, hjp]
              · by_cases hjq : j = q
                · simp [hip, hiq, hjq]
                · by_cases hij : x = j
                  · subst hij; simp [hip, hiq]
                  · simp [hip, hiq, hjp, hjq, hij, Ne.symm hij]
            · simp [hip, hiq, hxi, Ne.symm hxi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hip : i = p
      · simp [hip]
      · by_cases hiq : i = q
        · simp [hiq]
        · have hi_mem : i ∈ (Finset.univ.erase p).erase q :=
            Finset.mem_erase.mpr ⟨hiq, Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩⟩
          simp [hi_mem, hip, hiq]
    rw [hrest]
    by_cases hip : i = p <;> by_cases hjp : j = p <;> by_cases hiq : i = q <;> by_cases hjq : j = q
    all_goals try (subst_vars; exact (hpq rfl).elim)
    all_goals simp only [hip, hjp, hiq, hjq, hpq, hpq.symm, ↓reduceIte, ne_eq, not_true_eq_false,
      not_false_eq_true, false_and, true_and]
    all_goals try simp [Ne.symm hjp]
    all_goals try simp [Ne.symm hjq]
    all_goals nlinarith

/-- Block embedding of an `n × n` matrix `Q₀` into `(n + 1) × (n + 1)` fixing coordinate `k : Fin (n + 1)`. -/
private def liftBlock {n : ℕ} (k : Fin (n + 1)) (Q₀ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    if hi : i = k then (if j = k then 1 else 0)
    else if hj : j = k then 0
    else Q₀ (Fin.exists_succAbove_eq hi).choose (Fin.exists_succAbove_eq hj).choose

private lemma liftBlock_isOrthogonal {n : ℕ} (k : Fin (n + 1)) {Q₀ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₀ : IsOrthogonal Q₀) : IsOrthogonal (liftBlock k Q₀) := by
  have hch : ∀ t : Fin n, (Fin.exists_succAbove_eq (Fin.succAbove_ne k t)).choose = t := fun t =>
    Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne k t)).choose_spec
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [liftBlock, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [sum_split_succAbove k]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · subst hik; subst hjk; simp [Fin.succAbove_ne]
    · subst hik; simp [hjk, Ne.symm hjk, Fin.succAbove_ne]
    · subst hjk; simp [hik, Fin.succAbove_ne]
    · simp only [hik, hjk, ↓reduceDIte, ↓reduceIte, mul_zero, zero_add]
      have hterm : ∀ t : Fin n,
          (if h : k.succAbove t = k then 0 else Q₀ (Fin.exists_succAbove_eq h).choose (Fin.exists_succAbove_eq hik).choose) *
          (if h : k.succAbove t = k then 0 else Q₀ (Fin.exists_succAbove_eq h).choose (Fin.exists_succAbove_eq hjk).choose) =
          Q₀ t (Fin.exists_succAbove_eq hik).choose * Q₀ t (Fin.exists_succAbove_eq hjk).choose := fun t => by
        simp only [Fin.succAbove_ne, ↓reduceDIte, hch]
      simp_rw [hterm]
      have h := congrFun (congrFun hQ₀.1 (Fin.exists_succAbove_eq hik).choose) (Fin.exists_succAbove_eq hjk).choose
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      rw [h]
      refine if_congr ⟨fun heq => ?_, fun heq => ?_⟩ rfl rfl
      · rw [← (Fin.exists_succAbove_eq hik).choose_spec, ← (Fin.exists_succAbove_eq hjk).choose_spec, heq]
      · subst heq; rfl
  · ext i j
    simp only [liftBlock, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [sum_split_succAbove k]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · subst hik; subst hjk; simp [Fin.succAbove_ne]
    · subst hik; simp [hjk, Ne.symm hjk, Fin.succAbove_ne]
    · subst hjk; simp [hik, Fin.succAbove_ne]
    · simp only [hik, hjk, ↓reduceDIte, mul_zero, zero_add]
      have hterm : ∀ t : Fin n,
          (if h : k.succAbove t = k then 0 else Q₀ (Fin.exists_succAbove_eq hik).choose (Fin.exists_succAbove_eq h).choose) *
          (if h : k.succAbove t = k then 0 else Q₀ (Fin.exists_succAbove_eq hjk).choose (Fin.exists_succAbove_eq h).choose) =
          Q₀ (Fin.exists_succAbove_eq hik).choose t * Q₀ (Fin.exists_succAbove_eq hjk).choose t := fun t => by
        simp only [Fin.succAbove_ne, ↓reduceDIte, hch]
      simp_rw [hterm]
      have h := congrFun (congrFun hQ₀.2 (Fin.exists_succAbove_eq hik).choose) (Fin.exists_succAbove_eq hjk).choose
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      rw [h]
      refine if_congr ⟨fun heq => ?_, fun heq => ?_⟩ rfl rfl
      · rw [← (Fin.exists_succAbove_eq hik).choose_spec, ← (Fin.exists_succAbove_eq hjk).choose_spec, heq]
      · subst heq; rfl

/-- **Horn's Converse Theorem (1954) (100% from scratch via Chan–Li Givens-Rotation Induction)**:
    If `a ≺ b` in `ℝ^n`, there exists an orthogonal matrix `Q : Matrix (Fin n) (Fin n) ℝ` such that
    `(Q * Matrix.diagonal b * Qᵀ) i i = a i` for every `i : Fin n`. -/
theorem horn_converse_theorem :
    ∀ (n : ℕ) (a b : Fin n → ℝ), Majorizes a b →
      ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsOrthogonal Q ∧
        ∀ i : Fin n, (Q * Matrix.diagonal b * Qᵀ) i i = a i := by
  intro n
  induction n with
  | zero =>
    intro a b _
    exact ⟨1, ⟨by simp, by simp⟩, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro a b hab
    -- First sort both `a` and `b` descending via permutations `σ, τ`!
    obtain ⟨σ, hσ⟩ := exists_perm_antitone a
    obtain ⟨τ, hτ⟩ := exists_perm_antitone b
    -- Prove for antitone `a' = a ∘ σ` and `b' = b ∘ τ`, then conjugate by `permMat σ⁻¹` and `permMat τ`!
    suffices hsorted : ∀ (a' b' : Fin (n + 1) → ℝ), Antitone a' → Antitone b' → Majorizes a' b' →
        ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsOrthogonal Q ∧
          ∀ i : Fin (n + 1), (Q * Matrix.diagonal b' * Qᵀ) i i = a' i by
      obtain ⟨Q, hQorth, hQdiag⟩ := hsorted (a ∘ σ) (b ∘ τ) hσ hτ (hab.comp_equiv σ τ)
      -- Let `Q_tot = permMat σ.symm * Q * permMat τ`:
      -- `(permMat τ) * diag b * (permMat τ)ᵀ = diag (b ∘ τ)`!
      let Q_tot := permMat σ.symm * Q * permMat τ
      refine ⟨Q_tot, ((permMat_isOrthogonal σ.symm).mul hQorth).mul (permMat_isOrthogonal τ), fun i => ?_⟩
      have hconj : Q_tot * Matrix.diagonal b * Q_totᵀ =
          permMat σ.symm * (Q * Matrix.diagonal (b ∘ τ) * Qᵀ) * (permMat σ.symm)ᵀ := by
        dsimp only [Q_tot]
        rw [Matrix.transpose_mul, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
        have hmid : permMat τ * (Matrix.diagonal b * ((permMat τ)ᵀ * (Qᵀ * (permMat σ.symm)ᵀ))) =
            Matrix.diagonal (b ∘ τ) * (Qᵀ * (permMat σ.symm)ᵀ) := by
          rw [← Matrix.mul_assoc (Matrix.diagonal b), ← Matrix.mul_assoc (permMat τ),
            ← Matrix.mul_assoc (permMat τ) (Matrix.diagonal b), permMat_conj_diagonal τ b]
        rw [hmid]
      rw [hconj, permMat_conj_entry, hQdiag (σ.symm i)]
      simp [Function.comp_apply]
    -- Now prove the sorted antitone case!
    intro a b ha hb hmaj
    -- Base case `n = 0`: `a 0 = b 0`, `Q = 1`!
    cases n with
    | zero =>
      refine ⟨1, ⟨by simp, by simp⟩, fun i => ?_⟩
      have hi0 : i = 0 := Fin.ext (by have := i.2; omega)
      subst hi0
      have h0 : a 0 = b 0 := by simpa using hmaj.1
      simp [h0]
    | succ m =>
      -- `a 0 ≤ b 0` and `b (last) ≤ a 0`!
      have ha0_le_b0 : a 0 ≤ b 0 := by
        obtain ⟨T, hT1, hle⟩ := hmaj.2 {0}
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hT1
        simp only [Finset.sum_singleton] at hle
        exact le_trans hle (hb (Fin.zero_le j))
      have hblast_le_a0 : b (Fin.last (m + 1)) ≤ a 0 := by
        -- From `∑_{i ≠ last} b i ≥ ∑_{i ≠ 0} a i`? Even simpler: if `a 0 < b last`, then `∀ i, a i ≤ a 0 < b last ≤ b i`,
        -- so `∑ a < ∑ b`, contradicting `hmaj.1`!
        by_contra hlt; push Not at hlt
        have hstrict : ∑ i : Fin (m + 2), a i < ∑ i : Fin (m + 2), b i :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
            lt_of_le_of_lt (ha (Fin.zero_le i)) (lt_of_lt_of_le hlt (hb (Fin.le_last i)))
        linarith [hmaj.1]
      -- Find `k : Fin (m + 1)` such that `b k.succ ≤ a 0 ≤ b k.castSucc`!
      have hex_k : ∃ k : Fin (m + 1), b k.succ ≤ a 0 ∧ a 0 ≤ b k.castSucc := by
        let S := Finset.univ.filter (fun i : Fin (m + 2) => a 0 ≤ b i)
        have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ha0_le_b0⟩⟩
        let k₀ := S.max' hS_ne
        have hk₀_le : a 0 ≤ b k₀ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
        by_cases hlast : k₀ = Fin.last (m + 1)
        · -- `a 0 ≤ b (last)` and `b (last) ≤ a 0`, so `a 0 = b (last)`! Take `k = Fin.last m`!
          have heq : a 0 = b (Fin.last (m + 1)) := le_antisymm (hlast ▸ hk₀_le) hblast_le_a0
          refine ⟨Fin.last m, ?_, ?_⟩
          · have : (Fin.last m).succ = Fin.last (m + 1) := rfl
            rw [this, heq]
          · exact le_trans (le_of_eq heq) (hb (Fin.le_last _))
        · have hklt : k₀.1 < m + 1 := by
            have := k₀.2; have hne : k₀.1 ≠ m + 1 := fun h => hlast (Fin.ext h); omega
          refine ⟨⟨k₀.1, hklt⟩, ?_, hk₀_le⟩
          by_contra hgt; push Not at hgt
          have hmem : (⟨k₀.1, hklt⟩ : Fin (m + 1)).succ ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩
          have hle := Finset.le_max' S _ hmem
          have : k₀.1 + 1 ≤ k₀.1 := hle
          omega
      obtain ⟨k, hbk_succ, hbk_cast⟩ := hex_k
      -- Choose Givens angle `(c, s)` with `c^2 + s^2 = 1` and `c^2 b(k) + s^2 b(k+1) = a 0`!
      let t : ℝ := if b k.castSucc = b k.succ then 1 else (a 0 - b k.succ) / (b k.castSucc - b k.succ)
      have ht0 : 0 ≤ t := by
        dsimp only [t]; split_ifs with heq
        · norm_num
        · have hpos : 0 < b k.castSucc - b k.succ :=
            sub_pos.mpr (lt_of_le_of_ne (le_trans hbk_succ hbk_cast) (Ne.symm heq))
          exact div_nonneg (by linarith) (le_of_lt hpos)
      have ht1 : t ≤ 1 := by
        dsimp only [t]; split_ifs with heq
        · norm_num
        · have hpos : 0 < b k.castSucc - b k.succ :=
            sub_pos.mpr (lt_of_le_of_ne (le_trans hbk_succ hbk_cast) (Ne.symm heq))
          rw [div_le_one hpos]; linarith
      let c : ℝ := Real.sqrt t
      let s : ℝ := Real.sqrt (1 - t)
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp only [c, s]; rw [Real.sq_sqrt ht0, Real.sq_sqrt (by linarith)]; ring
      have ha0_comb : c ^ 2 * b k.castSucc + s ^ 2 * b k.succ = a 0 := by
        dsimp only [c, s]; rw [Real.sq_sqrt ht0, Real.sq_sqrt (by linarith)]
        dsimp only [t]; split_ifs with heq
        · have : a 0 = b k.castSucc := le_antisymm hbk_cast (heq ▸ hbk_succ)
          linarith
        · have hne : b k.castSucc - b k.succ ≠ 0 := sub_ne_zero.mpr heq
          field_simp [hne]; ring
      let b'val : ℝ := b k.castSucc + b k.succ - a 0
      have hb'_comb : s ^ 2 * b k.castSucc + c ^ 2 * b k.succ = b'val := by
        dsimp only [b'val]
        have : (c ^ 2 + s ^ 2) * b k.castSucc + (s ^ 2 + c ^ 2) * b k.succ =
            (c ^ 2 * b k.castSucc + s ^ 2 * b k.succ) + (s ^ 2 * b k.castSucc + c ^ 2 * b k.succ) := by ring
        rw [hcs, one_mul, show s ^ 2 + c ^ 2 = 1 by linarith, one_mul, ha0_comb] at this
        linarith
      -- Remaining `(m + 1)`-vectors: `aRest i = a i.succ` and `bRest j = if j = k then b'val else b (k.castSucc.succAbove j)`!
      let aRest : Fin (m + 1) → ℝ := fun i => a i.succ
      let bRest : Fin (m + 1) → ℝ := fun j => if j = k then b'val else b (k.castSucc.succAbove j)
      -- Prove `Majorizes aRest bRest` via the 2-case Chan–Li argument!
      have hbRest_anti : Antitone bRest := by
        intro i j hij
        have hb'_lo : b k.succ ≤ b'val := by dsimp only [b'val]; linarith
        have hb'_hi : b'val ≤ b k.castSucc := by dsimp only [b'val]; linarith
        dsimp only [bRest]
        by_cases hi : i = k <;> by_cases hj : j = k
        · rw [hi, hj]
        · rw [hi]; simp only [↓reduceIte, hj]
          have hlt : k.1 < j.1 := by have : k.1 ≤ j.1 := hi ▸ hij; have hne : k.1 ≠ j.1 := fun h => hj (Fin.ext h).symm; omega
          have hsucc : k.castSucc.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _ (by change k.1 ≤ j.1; omega)
          rw [hsucc]
          exact le_trans (hb (show k.succ ≤ j.succ from by change k.1 + 1 ≤ j.1 + 1; omega)) hb'_lo
        · rw [hj]; simp only [hi, ↓reduceIte]
          have hlt : i.1 < k.1 := by have : i.1 ≤ k.1 := hj ▸ hij; have hne : i.1 ≠ k.1 := fun h => hi (Fin.ext h); omega
          have hcast : k.castSucc.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ (by change i.1 < k.1; omega)
          rw [hcast]
          exact le_trans hb'_hi (hb (show i.castSucc ≤ k.castSucc from by change i.1 ≤ k.1; omega))
        · simp only [hi, hj, ↓reduceIte]
          exact hb ((Fin.succAboveOrderIso k.castSucc).monotone hij)
      have hmajRest : Majorizes aRest bRest := by
        -- First check total sum equality!
        have hsum_bRest : ∑ j : Fin (m + 1), bRest j = (∑ j : Fin (m + 2), b j) - a 0 := by
          have h1 := Finset.add_sum_erase Finset.univ bRest (Finset.mem_univ k)
          have h2 : ∑ j ∈ Finset.univ.erase k, bRest j =
              ∑ j ∈ (Finset.univ.erase k.castSucc).erase k.succ, b j := by
            refine Finset.sum_bij (fun j _ => k.castSucc.succAbove j) ?_ ?_ ?_ ?_
            · intro j hj
              have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨Fin.succAbove_ne k.castSucc j, Finset.mem_univ _⟩⟩
              intro heq
              have : k.castSucc.succAbove k = k.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
              rw [← this] at heq
              exact hjk (Fin.succAbove_right_injective heq)
            · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
            · intro y hy
              have hys : y ≠ k.succ := (Finset.mem_erase.mp hy).1
              have hyc : y ≠ k.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hyc
              refine ⟨j, Finset.mem_erase.mpr ⟨fun hjk => hys ?_, Finset.mem_univ j⟩, rfl⟩
              subst hjk; exact Fin.succAbove_of_le_castSucc _ _ le_rfl
            · intro j hj
              have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
              simp [bRest, hjk]
          have h3 : ∑ j : Fin (m + 2), b j =
              b k.castSucc + b k.succ + ∑ j ∈ (Finset.univ.erase k.castSucc).erase k.succ, b j := by
            have hne : k.succ ≠ k.castSucc := fun h => by have := congrArg Fin.val h; simp at this
            rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ k.castSucc),
              ← Finset.add_sum_erase (Finset.univ.erase k.castSucc) b (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
            ring
          have hbk_eq : bRest k = b'val := by simp [bRest]
          rw [← h1, hbk_eq, h2]; dsimp only [b'val]; linarith
        have hsum_aRest : ∑ i : Fin (m + 1), aRest i = (∑ i : Fin (m + 2), a i) - a 0 := by
          have := Fin.sum_univ_succ a; dsimp only [aRest]; linarith
        refine ⟨by linarith [hmaj.1], fun S => ?_⟩
        -- Choose `T = init (S.card)` (first `S.card` indices of `Fin (m + 1)`)!
        let r := S.card
        have hr_le : r ≤ m + 1 := by simpa using Finset.card_le_univ S
        let T : Finset (Fin (m + 1)) := Finset.univ.filter (fun j : Fin (m + 1) => j.1 < r)
        have hTcard : T.card = r := card_filter_lt hr_le
        refine ⟨T, hTcard, ?_⟩
        have haRest_anti : Antitone aRest := fun i j hij => ha (Fin.succ_le_succ_iff.mpr hij)
        have hS_le_T : ∑ i ∈ S, aRest i ≤ ∑ i ∈ T, aRest i := sum_le_sum_init_of_antitone haRest_anti S
        refine le_trans hS_le_T ?_
        -- Now prove `∑ i ∈ T, aRest i ≤ ∑ j ∈ T, bRest j` (Case 1: `r ≤ k.1`; Case 2: `k.1 < r`)!
        by_cases hrk : r ≤ k.1
        · -- Case 1: every `i ∈ T` has `i.1 < r ≤ k.1`, so `aRest i ≤ a 0 ≤ b k.castSucc ≤ b i.castSucc = bRest i`!
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_lt : i.1 < k.1 := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hrk
          have hi_ne : i ≠ k := fun h => by subst h; omega
          have hcast : k.castSucc.succAbove i = i.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (by change i.1 < k.1; omega)
          dsimp only [aRest, bRest]
          simp only [hi_ne, ↓reduceIte, hcast]
          exact le_trans (ha (Fin.zero_le _)) (le_trans hbk_cast (hb (show i.castSucc ≤ k.castSucc from by change i.1 ≤ k.1; omega)))
        · -- Case 2: `k.1 < r`, so `k ∈ T`! Add `a 0` to both sides and invoke `hmaj.2` on `insert 0 (T.map succ)`!
          push Not at hrk
          let Sbig : Finset (Fin (m + 2)) := Finset.univ.filter (fun i : Fin (m + 2) => i.1 < r + 1)
          have hSbig_a : ∑ i ∈ Sbig, a i = a 0 + ∑ i ∈ T, aRest i := by
            have h0mem : (0 : Fin (m + 2)) ∈ Sbig := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩
            rw [← Finset.add_sum_erase Sbig a h0mem]
            congr 1
            symm
            refine Finset.sum_bij (fun (i : Fin (m + 1)) _ => i.succ) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro i hi
              exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := (Finset.mem_filter.mp hi).2; simp; omega⟩⟩
            · intro _ _ _ _ h; exact Fin.succ_injective _ h
            · intro x hx
              obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hx).1
              have hlt := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp at hlt; omega⟩, rfl⟩
          have hSbig_b : ∑ j ∈ Sbig, b j = a 0 + ∑ j ∈ T, bRest j := by
            have hk_mem : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hrk⟩
            rw [← Finset.add_sum_erase T bRest hk_mem]
            have hkc_mem : k.castSucc ∈ Sbig := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
            have hks_mem : k.succ ∈ Sbig.erase k.castSucc :=
              Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩
            rw [← Finset.add_sum_erase Sbig b hkc_mem, ← Finset.add_sum_erase (Sbig.erase k.castSucc) b hks_mem]
            have hrest_eq : ∑ j ∈ (Sbig.erase k.castSucc).erase k.succ, b j =
                ∑ j ∈ T.erase k, bRest j := by
              symm
              refine Finset.sum_bij (fun j _ => k.castSucc.succAbove j) ?_ ?_ ?_ ?_
              · intro j hj
                have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
                have hjr : j.1 < r := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨Fin.succAbove_ne k.castSucc j,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
                · intro heq
                  have : k.castSucc.succAbove k = k.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
                  rw [← this] at heq; exact hjk (Fin.succAbove_right_injective heq)
                · by_cases hlt : j.1 < k.1
                  · rw [Fin.succAbove_of_castSucc_lt _ _ (by change j.1 < k.1; omega)]; simp; omega
                  · rw [Fin.succAbove_of_le_castSucc _ _ (by change k.1 ≤ j.1; omega)]; simp; omega
              · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
              · intro y hy
                have hys : y ≠ k.succ := (Finset.mem_erase.mp hy).1
                have hyc : y ≠ k.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
                have hyr : y.1 < r + 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).2
                obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hyc
                have hjk : j ≠ k := fun h => hys (by subst h; exact Fin.succAbove_of_le_castSucc _ _ le_rfl)
                refine ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩, rfl⟩
                by_cases hlt : j.1 < k.1
                · omega
                · rw [Fin.succAbove_of_le_castSucc _ _ (by change k.1 ≤ j.1; omega)] at hyr
                  simp at hyr; omega
              · intro j hj
                simp [bRest, (Finset.mem_erase.mp hj).1]
            have hbk_eq : bRest k = b'val := by simp [bRest]
            rw [hrest_eq, hbk_eq]; dsimp only [b'val]; ring
          obtain ⟨U, hUcard, hSU⟩ := hmaj.2 Sbig
          have hU_le := sum_le_sum_init_of_antitone hb U
          have hSbig_card : Sbig.card = r + 1 := card_filter_lt (by omega)
          have hU_init : Finset.univ.filter (fun i : Fin (m + 2) => i.1 < U.card) = Sbig := by
            rw [hUcard, hSbig_card]
          rw [hU_init] at hU_le
          linarith
      -- Apply IH to `(aRest, bRest)` on `Fin (m + 1)`!
      obtain ⟨Q₀, hQ₀_orth, hQ₀_diag⟩ := ih aRest bRest hmajRest
      -- Form `G = givensMat k.castSucc k.succ c s` and `Q = permMat σ_swap * liftBlock k.castSucc Q₀ * G`!
      have hkc_ne_ks : k.castSucc ≠ k.succ := fun h => by have := congrArg Fin.val h; simp at this
      let G := givensMat k.castSucc k.succ c s
      have hG_orth : IsOrthogonal G := givensMat_isOrthogonal hkc_ne_ks hcs
      let B₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := G * Matrix.diagonal b * Gᵀ
      -- Key fact: on every `(i, j)` with `i ≠ k.castSucc` and `j ≠ k.castSucc`, `B₁ i j = if i = j then bRest (...) else 0`!
      have hB₁_kk : B₁ k.castSucc k.castSucc = a 0 := by
        dsimp only [B₁, G, givensMat]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply,
          ↓reduceIte]
        have hinner : ∀ x : Fin (m + 2),
            (∑ y : Fin (m + 2),
              (if y = k.castSucc then c else if y = k.succ then s else 0) *
              (if y = x then b y else 0)) =
            (if x = k.castSucc then c else if x = k.succ then s else 0) * b x := fun x => by
          have : ∀ y : Fin (m + 2),
              (if y = k.castSucc then c else if y = k.succ then s else 0) * (if y = x then b y else 0) =
              if y = x then (if x = k.castSucc then c else if x = k.succ then s else 0) * b x else 0 := fun y => by
            by_cases hyx : y = x
            · subst hyx; simp
            · simp [hyx]
          simp_rw [this]; simp
        simp_rw [hinner]
        rw [sum_erase_two hkc_ne_ks]
        have hzero : ∑ x ∈ (Finset.univ.erase k.castSucc).erase k.succ,
            (if x = k.castSucc then c else if x = k.succ then s else 0) * b x *
            (if x = k.castSucc then c else if x = k.succ then s else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxs : x ≠ k.succ := (Finset.mem_erase.mp hx).1
          have hxc : x ≠ k.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hxs, hxc]
        rw [hzero, add_zero]
        simp only [↓reduceIte, hkc_ne_ks.symm]
        linarith
      have hB₁_sub : ∀ r t : Fin (m + 1),
          B₁ (k.castSucc.succAbove r) (k.castSucc.succAbove t) = if r = t then bRest r else 0 := by
        intro r t
        have hr_ne : k.castSucc.succAbove r ≠ k.castSucc := Fin.succAbove_ne k.castSucc r
        have ht_ne : k.castSucc.succAbove t ≠ k.castSucc := Fin.succAbove_ne k.castSucc t
        have hr_is_ks : k.castSucc.succAbove r = k.succ ↔ r = k := by
          have : k.castSucc.succAbove k = k.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
          rw [← this]; exact Fin.succAbove_right_injective.eq_iff
        have ht_is_ks : k.castSucc.succAbove t = k.succ ↔ t = k := by
          have : k.castSucc.succAbove k = k.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
          rw [← this]; exact Fin.succAbove_right_injective.eq_iff
        dsimp only [B₁, G, givensMat]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply,
          hr_ne, ht_ne, ↓reduceIte]
        have hinner : ∀ x : Fin (m + 2),
            (∑ y : Fin (m + 2),
              (if k.castSucc.succAbove r = k.succ then if y = k.castSucc then -s else if y = k.succ then c else 0
               else if k.castSucc.succAbove r = y then 1 else 0) * (if y = x then b y else 0)) =
            (if k.castSucc.succAbove r = k.succ then if x = k.castSucc then -s else if x = k.succ then c else 0
             else if k.castSucc.succAbove r = x then 1 else 0) * b x := fun x => by
          have : ∀ y : Fin (m + 2),
              (if k.castSucc.succAbove r = k.succ then if y = k.castSucc then -s else if y = k.succ then c else 0
               else if k.castSucc.succAbove r = y then 1 else 0) * (if y = x then b y else 0) =
              if y = x then
                (if k.castSucc.succAbove r = k.succ then if x = k.castSucc then -s else if x = k.succ then c else 0
                 else if k.castSucc.succAbove r = x then 1 else 0) * b x
              else 0 := fun y => by
            by_cases hyx : y = x
            · subst hyx; simp
            · simp [hyx]
          simp_rw [this]; simp
        simp_rw [hinner]
        by_cases hrk : r = k
        · have hrks : k.castSucc.succAbove r = k.succ := hr_is_ks.mpr hrk
          simp only [hrks, ↓reduceIte]
          by_cases htk : t = k
          · have htks : k.castSucc.succAbove t = k.succ := ht_is_ks.mpr htk
            simp only [htks, ↓reduceIte]
            rw [sum_erase_two hkc_ne_ks]
            have hzero : ∑ x ∈ (Finset.univ.erase k.castSucc).erase k.succ,
                (if x = k.castSucc then -s else if x = k.succ then c else 0) * b x *
                (if x = k.castSucc then -s else if x = k.succ then c else 0) = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have hxs : x ≠ k.succ := (Finset.mem_erase.mp hx).1
              have hxc : x ≠ k.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [hxs, hxc]
            rw [hzero, add_zero]
            simp only [↓reduceIte, hkc_ne_ks.symm, hrk, htk, bRest]
            linarith
          · have htks : k.castSucc.succAbove t ≠ k.succ := mt ht_is_ks.mp htk
            have hrt : r ≠ t := fun h => htk (hrk ▸ h.symm)
            simp only [htks, hrt, ↓reduceIte]
            refine Finset.sum_eq_zero fun x _ => ?_
            by_cases hxc : x = k.castSucc
            · subst hxc; simp [ht_ne]
            · by_cases hxs : x = k.succ
              · subst hxs; simp [htks]
              · simp [hxc, hxs]
        · have hrks : k.castSucc.succAbove r ≠ k.succ := mt hr_is_ks.mp hrk
          simp only [hrks, ↓reduceIte]
          by_cases htk : t = k
          · have htks : k.castSucc.succAbove t = k.succ := ht_is_ks.mpr htk
            have hrt : r ≠ t := fun h => hrk (htk ▸ h)
            simp only [htks, hrt, ↓reduceIte]
            refine Finset.sum_eq_zero fun x _ => ?_
            by_cases hxc : x = k.castSucc
            · subst hxc; simp [hr_ne]
            · by_cases hxs : x = k.succ
              · subst hxs; simp [hrks]
              · simp [hxc, hxs]
          · have htks : k.castSucc.succAbove t ≠ k.succ := mt ht_is_ks.mp htk
            simp only [htks, ↓reduceIte]
            have hterm : ∀ x : Fin (m + 2),
                (if k.castSucc.succAbove r = x then (1 : ℝ) else 0) * b x *
                (if k.castSucc.succAbove t = x then 1 else 0) =
                if x = k.castSucc.succAbove r then (if r = t then bRest r else 0) else 0 := fun x => by
              by_cases hx : x = k.castSucc.succAbove r
              · subst hx
                by_cases hrt : r = t
                · subst hrt; simp [bRest, hrk]
                · have hne : k.castSucc.succAbove t ≠ k.castSucc.succAbove r :=
                    fun h => hrt (Fin.succAbove_right_injective h).symm
                  simp [hrt, hne]
              · have hne : k.castSucc.succAbove r ≠ x := Ne.symm hx
                simp [hx, hne]
            simp_rw [hterm]; simp
      -- Now form `Q₁ = liftBlock k.castSucc Q₀ * G`: its diagonal has `a 0` at `k.castSucc` and `aRest r` at `k.castSucc.succAbove r`!
      let Q₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := liftBlock k.castSucc Q₀ * G
      have hQ₁_orth : IsOrthogonal Q₁ := (liftBlock_isOrthogonal k.castSucc hQ₀_orth).mul hG_orth
      have hQ₁_kk : (Q₁ * Matrix.diagonal b * Q₁ᵀ) k.castSucc k.castSucc = a 0 := by
        have hrew : Q₁ * Matrix.diagonal b * Q₁ᵀ = liftBlock k.castSucc Q₀ * B₁ * (liftBlock k.castSucc Q₀)ᵀ := by
          dsimp only [Q₁, B₁]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        rw [hrew]
        simp only [liftBlock, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ↓reduceDIte]
        have h1 : ∀ x : Fin (m + 2), (∑ y : Fin (m + 2), (if y = k.castSucc then (1 : ℝ) else 0) * B₁ y x) = B₁ k.castSucc x := fun x => by
          have : ∀ y : Fin (m + 2), (if y = k.castSucc then (1 : ℝ) else 0) * B₁ y x =
              if y = k.castSucc then B₁ k.castSucc x else 0 := fun y => by by_cases h : y = k.castSucc <;> simp [h]
          simp_rw [this]; simp
        simp_rw [h1]
        have h2 : ∀ x : Fin (m + 2), B₁ k.castSucc x * (if x = k.castSucc then (1 : ℝ) else 0) =
            if x = k.castSucc then B₁ k.castSucc k.castSucc else 0 := fun x => by
          by_cases h : x = k.castSucc <;> simp [h]
        simp_rw [h2]; simp
        exact hB₁_kk
      have hQ₁_rest : ∀ r : Fin (m + 1),
          (Q₁ * Matrix.diagonal b * Q₁ᵀ) (k.castSucc.succAbove r) (k.castSucc.succAbove r) = aRest r := by
        intro r
        have hrew : Q₁ * Matrix.diagonal b * Q₁ᵀ = liftBlock k.castSucc Q₀ * B₁ * (liftBlock k.castSucc Q₀)ᵀ := by
          dsimp only [Q₁, B₁]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        rw [hrew]
        have hr_ne : k.castSucc.succAbove r ≠ k.castSucc := Fin.succAbove_ne k.castSucc r
        have hch : ∀ t : Fin (m + 1), (Fin.exists_succAbove_eq (Fin.succAbove_ne k.castSucc t)).choose = t := fun t =>
          Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne k.castSucc t)).choose_spec
        simp only [liftBlock, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hr_ne, ↓reduceDIte]
        rw [sum_split_succAbove k.castSucc]
        simp only [↓reduceDIte, mul_zero, zero_add]
        have hterm : ∀ t : Fin (m + 1),
            (∑ y : Fin (m + 2), (if hy : y = k.castSucc then 0 else Q₀ (Fin.exists_succAbove_eq hr_ne).choose (Fin.exists_succAbove_eq hy).choose) *
              B₁ y (k.castSucc.succAbove t)) *
            (if ht : k.castSucc.succAbove t = k.castSucc then 0 else Q₀ (Fin.exists_succAbove_eq hr_ne).choose (Fin.exists_succAbove_eq ht).choose) =
            (∑ u : Fin (m + 1), Q₀ r u * (if u = t then bRest u else 0)) * Q₀ r t := fun t => by
          rw [sum_split_succAbove k.castSucc]
          simp only [↓reduceDIte, zero_mul, zero_add, Fin.succAbove_ne, hch]
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hB₁_sub u t]
        simp_rw [hterm]
        have hQ₀_eq := hQ₀_diag r
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply] at hQ₀_eq
        exact hQ₀_eq
      -- Finally permute `k.castSucc ↦ 0` and `k.castSucc.succAbove r ↦ r.succ` via an orthogonal permutation matrix `P`!
      let π : Equiv.Perm (Fin (m + 2)) :=
        { toFun := fun i => if h : i = 0 then k.castSucc else k.castSucc.succAbove (Fin.exists_succ_eq.mpr h).choose
          invFun := fun j => if h : j = k.castSucc then 0 else (Fin.exists_succAbove_eq h).choose.succ
          left_inv := fun i => by
            by_cases hi : i = 0
            · simp [hi]
            · simp only [hi, ↓reduceDIte, Fin.succAbove_ne]
              have hch : (Fin.exists_succAbove_eq (Fin.succAbove_ne k.castSucc (Fin.exists_succ_eq.mpr hi).choose)).choose =
                  (Fin.exists_succ_eq.mpr hi).choose :=
                Fin.succAbove_right_injective
                  (Fin.exists_succAbove_eq (Fin.succAbove_ne k.castSucc (Fin.exists_succ_eq.mpr hi).choose)).choose_spec
              rw [hch]; exact (Fin.exists_succ_eq.mpr hi).choose_spec
          right_inv := fun j => by
            by_cases hj : j = k.castSucc
            · simp [hj]
            · simp only [hj, ↓reduceDIte, Fin.succ_ne_zero]
              have hch : (Fin.exists_succ_eq.mpr (Fin.succ_ne_zero (Fin.exists_succAbove_eq hj).choose)).choose =
                  (Fin.exists_succAbove_eq hj).choose :=
                Fin.succ_injective _
                  (Fin.exists_succ_eq.mpr (Fin.succ_ne_zero (Fin.exists_succAbove_eq hj).choose)).choose_spec
              rw [hch]; exact (Fin.exists_succAbove_eq hj).choose_spec }
      let Q := permMat π * Q₁
      refine ⟨Q, (permMat_isOrthogonal π).mul hQ₁_orth, fun i => ?_⟩
      let X := Q₁ * Matrix.diagonal b * Q₁ᵀ
      have hconj : Q * Matrix.diagonal b * Qᵀ = permMat π * X * (permMat π)ᵀ := by
        dsimp only [Q, X]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [hconj, permMat_conj_entry]
      by_cases hi0 : i = 0
      · subst hi0; have hπ0 : π 0 = k.castSucc := by simp [π]
        rw [hπ0]; exact hQ₁_kk
      · obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hi0
        have hπr : π r.succ = k.castSucc.succAbove r := by
          have hne : r.succ ≠ 0 := Fin.succ_ne_zero r
          have hch : (Fin.exists_succ_eq.mpr hne).choose = r :=
            Fin.succ_injective _ (Fin.exists_succ_eq.mpr hne).choose_spec
          simp [π, hne]
        rw [hπr]; exact hQ₁_rest r

/-- **Hardy–Littlewood–Pólya Converse Theorem (1929) (via Horn's Orthostochastic Witness)**:
    If `a ≺ b` in `ℝ^n`, then there exists a doubly stochastic (indeed orthostochastic!) matrix
    `M` such that `M *ᵥ b = a`. -/
theorem hardy_littlewood_polya_converse {n : ℕ} {a b : Fin n → ℝ} (hab : Majorizes a b) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, IsDoublyStochastic M ∧ M *ᵥ b = a := by
  obtain ⟨Q, hQorth, hQdiag⟩ := horn_converse_theorem n a b hab
  refine ⟨Matrix.of fun i j => (Q i j) ^ 2, orthostochastic_isDoublyStochastic hQorth, ?_⟩
  funext i
  rw [← hQdiag i]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mulVec, dotProduct, Matrix.of_apply]
  have h1 : ∀ x : Fin n, (∑ y : Fin n, Q i y * (if y = x then b y else 0)) = Q i x * b x := fun x => by
    have : ∀ y : Fin n, Q i y * (if y = x then b y else 0) = if y = x then Q i y * b y else 0 :=
      fun y => by split_ifs <;> ring
    simp_rw [this]; simp
  simp_rw [h1]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Complete Schur–Horn & Hardy–Littlewood–Pólya Equivalence Theorem (1923/1929/1954)**:
    For ANY two vectors `a, b : Fin n → ℝ`, the following three conditions are equivalent:
    (1) `a` is majorized by `b` (`Majorizes a b`);
    (2) `a = M *ᵥ b` for some doubly stochastic matrix `M`;
    (3) `a` is the diagonal of `Q * diagonal b * Qᵀ` for some orthogonal matrix `Q`. -/
theorem schur_horn_hlp_iff {n : ℕ} (a b : Fin n → ℝ) :
    (Majorizes a b ↔ ∃ M : Matrix (Fin n) (Fin n) ℝ, IsDoublyStochastic M ∧ M *ᵥ b = a) ∧
    (Majorizes a b ↔ ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsOrthogonal Q ∧
      ∀ i : Fin n, (Q * Matrix.diagonal b * Qᵀ) i i = a i) := by
  refine ⟨⟨hardy_littlewood_polya_converse, ?_⟩, ⟨horn_converse_theorem n a b, ?_⟩⟩
  · rintro ⟨M, hM, rfl⟩; exact doublyStochastic_majorizes hM b
  · rintro ⟨Q, hQ, hdiag⟩
    have heq : a = fun i => (Q * Matrix.diagonal b * Qᵀ) i i := funext fun i => (hdiag i).symm
    rw [heq]; exact schur_orthogonal_majorizes hQ b

end SchurHornMajorization
