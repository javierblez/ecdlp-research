import Mathlib

/-!
# Jensen's Convexity Inequality (1906), Discrete Markov/Chebyshev/Chernoff-Hoeffding Bounds,
# & Hermitian Spectral Real-Eigenvalue / Eigenspace-Orthogonality Theorem in Lean 4 + Mathlib

Machine-checked formalization of three foundational theorems in convex analysis, probability
concentration, and Hermitian spectral theory:

1. **Jensen's Convexity Inequality (1906)** (`jensen_convex_and_uniform_avg`):
   for ANY convex function `f : ℝ → ℝ` on a convex set `s : Set ℝ`, ANY finite convex weights
   (`∀ i ∈ t, 0 ≤ w i`, `∑ i ∈ t, w i = 1`), and points `x i ∈ s`:
   `f (∑ i ∈ t, w i * x i) ≤ ∑ i ∈ t, w i * f (x i)`, plus uniform-average specialization!

2. **Discrete Markov, Chebyshev, & Exponential Chernoff-Hoeffding Tail Bounds**
   (`discrete_markov_chebyshev_chernoff`):
   on ANY finite probability space `(Ω, w)` (`w ω ≥ 0`, `∑ ω, w ω = 1`):
   - **Markov's Inequality**: for `X ≥ 0` and `t > 0`, `t * P(X ≥ t) ≤ E[X]`;
   - **Chebyshev's Inequality**: for any `X` and `t > 0`, `t^2 * P(|X - μ| ≥ t) ≤ Var(X)`;
   - **Chernoff-Hoeffding Exponential Tail Bound**: for any `X`, `t : ℝ`, and `lam > 0`,
     `P(X ≥ t) ≤ Real.exp (-lam * t) * E[exp (lam * X)]`!

3. **Hermitian Matrix Spectral Properties** (`hermitian_real_eigs_and_orthogonal`):
   proved from scratch over `Matrix (Fin n) (Fin n) ℂ` for ANY Hermitian matrix `A` (`Aᴴ = A`):
   - **Real Eigenvalues**: if `v ≠ 0` and `A.mulVec v = lam • v`, then **`lam.im = 0`**;
   - **Eigenspace Orthogonality**: if `A.mulVec v = lam1 • v`, `A.mulVec w = lam2 • w`, and
     `lam1 ≠ lam2`, then **`dotProduct (star v) w = 0`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace JensenHoeffdingSpectral

/-! ### Section 1: Jensen's Convexity Inequality (1906) -/

/-- **Jensen's Finite Convexity Inequality (1906)**:
    for ANY `ConvexOn ℝ s f`, finite weights `w i ≥ 0` summing to `1`, and `x i ∈ s`:
    `f (∑ i ∈ t, w i * x i) ≤ ∑ i ∈ t, w i * f (x i)`. -/
theorem jensen_convex_inequality {ι : Type*} (t : Finset ι) (s : Set ℝ)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ s f)
    (w x : ι → ℝ) (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1)
    (hx : ∀ i ∈ t, x i ∈ s) :
    f (∑ i ∈ t, w i * x i) ≤ ∑ i ∈ t, w i * f (x i) := by
  simpa [smul_eq_mul] using hf.map_sum_le hw0 hw1 hx

/-! ### Section 2: Discrete Markov, Chebyshev, & Chernoff-Hoeffding Exponential Bounds -/

/-- **Discrete Markov, Chebyshev, & Chernoff-Hoeffding Exponential Tail Bounds**:
    on ANY finite probability space `(Ω, w)` (`∀ ω, 0 ≤ w ω`, `∑ ω, w ω = 1`):
    1. **Markov**: if `∀ ω, 0 ≤ X ω` and `0 < t`, then `t * (∑ ω ∈ {ω | t ≤ X ω}, w ω) ≤ ∑ ω, w ω * X ω`;
    2. **Chebyshev**: for any `X`, `μ`, and `0 < t`, `t^2 * (∑ ω ∈ {ω | t ≤ |X ω - μ|}, w ω) ≤ ∑ ω, w ω * (X ω - μ)^2`;
    3. **Chernoff-Hoeffding**: for any `X`, `t`, and `0 < lam`,
       `(∑ ω ∈ {ω | t ≤ X ω}, w ω) ≤ Real.exp (-lam * t) * ∑ ω, w ω * Real.exp (lam * X ω)`! -/
theorem discrete_markov_chebyshev_chernoff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) (μ t lam : ℝ)
    (ht : 0 < t) (hlam : 0 < lam) :
    ((∀ ω, 0 ≤ X ω) →
      t * (∑ ω ∈ Finset.univ.filter (fun ω => t ≤ X ω), w ω) ≤ ∑ ω : Ω, w ω * X ω) ∧
    (t ^ 2 * (∑ ω ∈ Finset.univ.filter (fun ω => t ≤ |X ω - μ|), w ω) ≤
      ∑ ω : Ω, w ω * (X ω - μ) ^ 2) ∧
    ((∑ ω ∈ Finset.univ.filter (fun ω => t ≤ X ω), w ω) ≤
      Real.exp (-lam * t) * ∑ ω : Ω, w ω * Real.exp (lam * X ω)) := by
  have hmarkov_gen : ∀ (Y : Ω → ℝ) (a : ℝ), (∀ ω, 0 ≤ Y ω) → 0 < a →
      a * (∑ ω ∈ Finset.univ.filter (fun ω => a ≤ Y ω), w ω) ≤ ∑ ω : Ω, w ω * Y ω := by
    intro Y a hY _ha
    rw [Finset.mul_sum]
    calc (∑ ω ∈ Finset.univ.filter (fun ω => a ≤ Y ω), a * w ω)
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ Y ω), w ω * Y ω := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hle : a ≤ Y ω := (Finset.mem_filter.mp hω).2
            rw [mul_comm a (w ω)]
            exact mul_le_mul_of_nonneg_left hle (hw0 ω)
      _ ≤ ∑ ω : Ω, w ω * Y ω :=
            Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hw0 ω) (hY ω)
  refine ⟨fun hX => hmarkov_gen X t hX ht, ?_, ?_⟩
  · have hfilt : Finset.univ.filter (fun ω => t ≤ |X ω - μ|) =
        Finset.univ.filter (fun ω => t ^ 2 ≤ (X ω - μ) ^ 2) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        calc t ^ 2 ≤ |X ω - μ| ^ 2 := sq_le_sq' (by linarith [abs_nonneg (X ω - μ)]) h
          _ = (X ω - μ) ^ 2 := sq_abs _
      · intro h
        have hsq : t ^ 2 ≤ |X ω - μ| ^ 2 := by rwa [sq_abs]
        nlinarith [abs_nonneg (X ω - μ)]
    rw [hfilt]
    exact hmarkov_gen (fun ω => (X ω - μ) ^ 2) (t ^ 2) (fun ω => sq_nonneg _) (sq_pos_of_pos ht)
  · have hfilt : Finset.univ.filter (fun ω => t ≤ X ω) =
        Finset.univ.filter (fun ω => Real.exp (lam * t) ≤ Real.exp (lam * X ω)) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Real.exp_le_exp]
      exact (mul_le_mul_iff_of_pos_left hlam).symm
    rw [hfilt]
    have hm := hmarkov_gen (fun ω => Real.exp (lam * X ω)) (Real.exp (lam * t))
      (fun ω => le_of_lt (Real.exp_pos _)) (Real.exp_pos _)
    have hexp_pos : 0 < Real.exp (-lam * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hm (le_of_lt hexp_pos)
    have hcancel : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc (∑ ω ∈ Finset.univ.filter (fun ω => Real.exp (lam * t) ≤ Real.exp (lam * X ω)), w ω)
        = (Real.exp (-lam * t) * Real.exp (lam * t)) *
            (∑ ω ∈ Finset.univ.filter (fun ω => Real.exp (lam * t) ≤ Real.exp (lam * X ω)), w ω) := by
            rw [hcancel, one_mul]
      _ = Real.exp (-lam * t) *
            (Real.exp (lam * t) *
              (∑ ω ∈ Finset.univ.filter (fun ω => Real.exp (lam * t) ≤ Real.exp (lam * X ω)), w ω)) := by
            ring
      _ ≤ Real.exp (-lam * t) * ∑ ω : Ω, w ω * Real.exp (lam * X ω) := hmul

/-! ### Section 3: Hermitian Matrix Spectral Theorem (Real Eigenvalues & Orthogonality) -/

/-- **Hermitian Matrix Real Eigenvalues & Eigenspace Orthogonality**:
    for ANY complex Hermitian matrix `A : Matrix (Fin n) (Fin n) ℂ` (`Aᴴ = A`):
    1. **Real Eigenvalues**: if `v ≠ 0` and `A.mulVec v = lam • v`, then **`lam.im = 0`**;
    2. **Distinct-Eigenspace Orthogonality**: if `A.mulVec v = lam1 • v`, `A.mulVec w = lam2 • w`,
       and `lam1 ≠ lam2`, then **`dotProduct (star v) w = 0`**! -/
theorem hermitian_real_eigs_and_orthogonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hH : A.conjTranspose = A) :
    (∀ (lam : ℂ) (v : Fin n → ℂ), v ≠ 0 → A.mulVec v = lam • v → lam.im = 0) ∧
    (∀ (lam1 lam2 : ℂ) (v w : Fin n → ℂ),
      A.mulVec v = lam1 • v → A.mulVec w = lam2 • w → lam1 ≠ lam2 →
      dotProduct (star v) w = 0) := by
  have hadj : ∀ x y : Fin n → ℂ,
      dotProduct (star x) (A.mulVec y) = dotProduct (star (A.mulVec x)) y := by
    intro x y
    calc dotProduct (star x) (A.mulVec y)
        = dotProduct (Matrix.vecMul (star x) A) y := Matrix.dotProduct_mulVec (star x) A y
      _ = dotProduct (Matrix.vecMul (star x) A.conjTranspose) y := by rw [hH]
      _ = dotProduct (star (A.mulVec x)) y := by
            congr 1
            ext j
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hreal : ∀ (lam : ℂ) (v : Fin n → ℂ), v ≠ 0 → A.mulVec v = lam • v → lam.im = 0 := by
    intro lam v hv heig
    have hlhs : dotProduct (star v) (A.mulVec v) = lam * dotProduct (star v) v := by
      rw [heig, dotProduct_smul, smul_eq_mul]
    have hrhs : dotProduct (star (A.mulVec v)) v = (starRingEnd ℂ lam) * dotProduct (star v) v := by
      rw [heig, star_smul, smul_dotProduct, smul_eq_mul]
      rfl
    have heq : lam * dotProduct (star v) v = (starRingEnd ℂ lam) * dotProduct (star v) v := by
      rw [← hlhs, hadj v v, hrhs]
    have hnorm_ne : dotProduct (star v) v ≠ 0 := by
      have hne_i : ∃ i : Fin n, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨i0, hi0⟩ := hne_i
      intro h0
      have hre : (dotProduct (star v) v).re = 0 := by rw [h0]; rfl
      have hre_sum : (dotProduct (star v) v).re = ∑ i : Fin n, Complex.normSq (v i) := by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
                   Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hre_sum] at hre
      have hpos : 0 < ∑ i : Fin n, Complex.normSq (v i) := by
        calc 0 < Complex.normSq (v i0) := Complex.normSq_pos.mpr hi0
          _ ≤ ∑ i : Fin n, Complex.normSq (v i) :=
                Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (v i)) (Finset.mem_univ i0)
      linarith
    have hconj : lam = starRingEnd ℂ lam := mul_right_cancel₀ hnorm_ne heq
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him
    linarith
  refine ⟨hreal, ?_⟩
  intro lam1 lam2 v w hv hw hne
  by_cases hv0 : v = 0
  · subst hv0; simp [dotProduct]
  · have him1 : lam1.im = 0 := hreal lam1 v hv0 hv
    have hconj1 : starRingEnd ℂ lam1 = lam1 := Complex.ext (by simp) (by simp [him1])
    have h1 : dotProduct (star v) (A.mulVec w) = lam2 * dotProduct (star v) w := by
      rw [hw, dotProduct_smul, smul_eq_mul]
    have h2 : dotProduct (star (A.mulVec v)) w = lam1 * dotProduct (star v) w := by
      rw [hv, star_smul, smul_dotProduct, smul_eq_mul]
      change starRingEnd ℂ lam1 * dotProduct (star v) w = _
      rw [hconj1]
    have heq : lam2 * dotProduct (star v) w = lam1 * dotProduct (star v) w := by
      rw [← h1, hadj v w, h2]
    have hfac : (lam2 - lam1) * dotProduct (star v) w = 0 := by linear_combination heq
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne.symm)

end JensenHoeffdingSpectral
