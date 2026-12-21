import Mathlib

/-!
# Hahn-Banach Norm-Preserving Extension (1927), Baire Category Theorem (1899),
# & Positive-Definite Hermitian Strict Eigenvalue Positivity in Standalone Lean 4 + Mathlib

Machine-checked formalization of three fundamental theorems of functional analysis, topology,
and positive-definite matrix theory:

1. **Hahn-Banach Norm-Preserving Extension Theorem (1927 / 1929)** (`hahn_banach_norm_preserving`):
   for ANY normed real vector space `E`, ANY subspace `p : Submodule ℝ E`, and ANY continuous
   linear functional `f : StrongDual ℝ p`, there exists a continuous extension `g : StrongDual ℝ E`
   such that `(∀ x : p, g x = f x) ∧ ‖g‖ = ‖f‖`!

2. **Baire Category Theorem (Baire 1899)** (`baire_category_dense_iInter`):
   in ANY complete metric space `X`, the countable intersection `⋂ n : ℕ, U n` of dense open
   sets `U : ℕ → Set X` is dense in `X`!

3. **Positive-Definite Hermitian Matrix Strict Eigenvalue Positivity & Invertibility**
   (`posdef_eigenvalue_strictly_pos_and_nonsingular`):
   proved from scratch over `Matrix (Fin n) (Fin n) ℂ`! If `A` is Hermitian (`Aᴴ = A`) and
   strictly positive-definite (`∀ v : Fin n → ℂ, v ≠ 0 → 0 < (dotProduct (star v) (A.mulVec v)).re`),
   then:
   - EVERY eigenvalue `lam` of `A` is strictly real and strictly positive (`lam.im = 0 ∧ 0 < lam.re`),
   - `A.mulVec` is injective (trivial kernel), AND
   - **`A.det ≠ 0`** (nonsingularity)!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace HahnBanachBairePosDef

/-! ### Section 1: Hahn-Banach Norm-Preserving Extension Theorem (1927 / 1929) -/

/-- **Hahn-Banach Norm-Preserving Extension Theorem**:
    every continuous linear functional `f` on a subspace `p` of a real normed space `E`
    extends to a continuous linear functional `g` on all of `E` with exact operator norm
    preservation `‖g‖ = ‖f‖`! -/
theorem hahn_banach_norm_preserving {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Submodule ℝ E) (f : StrongDual ℝ p) :
    ∃ g : StrongDual ℝ E, (∀ x : p, g x = f x) ∧ ‖g‖ = ‖f‖ :=
  exists_extension_norm_eq p f

/-! ### Section 2: Baire Category Theorem (Baire 1899) -/

/-- **Baire Category Theorem (1899)**:
    in ANY complete metric space `X`, the countable intersection of dense open sets is dense! -/
theorem baire_category_dense_iInter {X : Type*} [MetricSpace X] [CompleteSpace X]
    (U : ℕ → Set X) (hopen : ∀ n, IsOpen (U n)) (hdense : ∀ n, Dense (U n)) :
    Dense (⋂ n : ℕ, U n) :=
  dense_iInter_of_isOpen hopen hdense

/-! ### Section 3: Positive-Definite Hermitian Eigenvalue Positivity & Nonsingularity -/

/-- **Positive-Definite Hermitian Strict Eigenvalue Positivity & Nonsingularity**:
    for ANY Hermitian matrix `A : Matrix (Fin n) (Fin n) ℂ` (`Aᴴ = A`) satisfying
    `∀ v ≠ 0, 0 < (dotProduct (star v) (A.mulVec v)).re`:
    1. Every eigenvalue `lam` with nonzero eigenvector `v` satisfies **`lam.im = 0 ∧ 0 < lam.re`**,
    2. `A.mulVec` has trivial kernel (`∀ v, A.mulVec v = 0 → v = 0`), AND
    3. **`A.det ≠ 0`**! -/
theorem posdef_eigenvalue_strictly_pos_and_nonsingular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hH : A.conjTranspose = A)
    (hpd : ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (dotProduct (star v) (A.mulVec v)).re) :
    (∀ (lam : ℂ) (v : Fin n → ℂ), v ≠ 0 → A.mulVec v = lam • v → lam.im = 0 ∧ 0 < lam.re) ∧
    (∀ v : Fin n → ℂ, A.mulVec v = 0 → v = 0) ∧
    A.det ≠ 0 := by
  have hnorm_re : ∀ v : Fin n → ℂ,
      (dotProduct (star v) v).re = ∑ i : Fin n, Complex.normSq (v i) ∧
      (dotProduct (star v) v).im = 0 := by
    intro v
    constructor
    · simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
                 Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp only [dotProduct, Complex.im_sum, Pi.star_apply, RCLike.star_def,
                 Complex.mul_im, Complex.conj_re, Complex.conj_im]
      refine Finset.sum_eq_zero fun i _ => by ring
  have hnorm_pos : ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (dotProduct (star v) v).re := by
    intro v hv
    have hne : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨i0, hi0⟩ := hne
    rw [(hnorm_re v).1]
    calc 0 < Complex.normSq (v i0) := Complex.normSq_pos.mpr hi0
      _ ≤ ∑ i : Fin n, Complex.normSq (v i) :=
            Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (v i)) (Finset.mem_univ i0)
  have heig_pos : ∀ (lam : ℂ) (v : Fin n → ℂ), v ≠ 0 → A.mulVec v = lam • v →
      lam.im = 0 ∧ 0 < lam.re := by
    intro lam v hv heig
    have hadj : dotProduct (star v) (A.mulVec v) = dotProduct (star (A.mulVec v)) v := by
      calc dotProduct (star v) (A.mulVec v)
          = dotProduct (Matrix.vecMul (star v) A) v := Matrix.dotProduct_mulVec (star v) A v
        _ = dotProduct (Matrix.vecMul (star v) A.conjTranspose) v := by rw [hH]
        _ = dotProduct (star (A.mulVec v)) v := by
              congr 1; ext j
              simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    have hvv_pos : 0 < (dotProduct (star v) v).re := hnorm_pos v hv
    have hvv_ne : dotProduct (star v) v ≠ 0 := fun h0 => by
      rw [h0] at hvv_pos; norm_num at hvv_pos
    have hlhs : dotProduct (star v) (A.mulVec v) = lam * dotProduct (star v) v := by
      rw [heig, dotProduct_smul, smul_eq_mul]
    have hrhs : dotProduct (star (A.mulVec v)) v = (starRingEnd ℂ lam) * dotProduct (star v) v := by
      rw [heig, star_smul, smul_dotProduct, smul_eq_mul]; rfl
    have hconj : lam = starRingEnd ℂ lam :=
      mul_right_cancel₀ hvv_ne (by rw [← hlhs, hadj, hrhs])
    have him : lam.im = 0 := by
      have := congrArg Complex.im hconj
      simp only [Complex.conj_im] at this
      linarith
    have hq_pos : 0 < (dotProduct (star v) (A.mulVec v)).re := hpd v hv
    rw [hlhs, Complex.mul_re, him, (hnorm_re v).2, mul_zero, sub_zero] at hq_pos
    have hre : 0 < lam.re := pos_of_mul_pos_left hq_pos (le_of_lt hvv_pos)
    exact ⟨him, hre⟩
  have hker : ∀ v : Fin n → ℂ, A.mulVec v = 0 → v = 0 := by
    intro v hv
    by_contra hne
    have hpos := hpd v hne
    rw [hv, dotProduct_zero] at hpos
    norm_num at hpos
  have hdet : A.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hv_ne (hker v hv_ker)
  exact ⟨heig_pos, hker, hdet⟩

end HahnBanachBairePosDef
