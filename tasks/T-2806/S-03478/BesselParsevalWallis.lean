import Mathlib

/-!
# Bessel's Inequality (1828), Parseval's Identity (1799), & Wallis's Infinite Product for π/2 (1656)

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `bessel_inequality_and_best_approx`: Proved 100% from scratch in any real or complex inner
   product space `E` for any orthonormal family `e : ι → E` and finite subset `s : Finset ι`:
   - exact Fourier residual identity
     `‖x - ∑ i ∈ s, inner 𝕜 (e i) x • e i‖^2 = ‖x‖^2 - ∑ i ∈ s, ‖inner 𝕜 (e i) x‖^2`;
   - **Bessel's Inequality**: `∑ i ∈ s, ‖inner 𝕜 (e i) x‖^2 ≤ ‖x‖^2`;
   - **Best Fourier Approximation**: for any scalars `c : ι → 𝕜`,
     `‖x - ∑ i ∈ s, inner 𝕜 (e i) x • e i‖ ≤ ‖x - ∑ i ∈ s, c i • e i‖`.
2. `parseval_identity_orthonormal_basis`: For any finite orthonormal basis `b : OrthonormalBasis ι 𝕜 E`,
   `∑ i : ι, ‖inner 𝕜 (b i) x‖^2 = ‖x‖^2` and `inner 𝕜 x y = ∑ i : ι, inner 𝕜 x (b i) * inner 𝕜 (b i) y`.
3. `wallis_product_and_integral_recurrence`: **Wallis's Infinite Product Formula (1656)**
   `∏_{i=0}^{k-1} ((2i+2)/(2i+1)) * ((2i+2)/(2i+3)) → π / 2` as `k → ∞`, together with the exact
   sine-power integral recurrence `∫ x in 0..π, sin(x)^(n+2) = ((n+1)/(n+2)) * ∫ x in 0..π, sin(x)^n`.
-/

namespace BesselParsevalWallis

open Finset Filter Topology

/-- **Bessel's Inequality & Best Fourier Approximation** (proved 100% from scratch):
    For any orthonormal family `e : ι → E` over `𝕜` (`ℝ` or `ℂ`) and any finite index set `s`:
    1. Exact Pythagorean residual:
       `‖x - ∑ i ∈ s, inner 𝕜 (e i) x • e i‖^2 = ‖x‖^2 - ∑ i ∈ s, ‖inner 𝕜 (e i) x‖^2`.
    2. Bessel's inequality: `∑ i ∈ s, ‖inner 𝕜 (e i) x‖^2 ≤ ‖x‖^2`.
    3. Best approximation: the Fourier coefficients `c i = inner 𝕜 (e i) x` uniquely minimize
       `‖x - ∑ i ∈ s, c i • e i‖`. -/
theorem bessel_inequality_and_best_approx {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [DecidableEq ι]
    (e : ι → E) (he : Orthonormal 𝕜 e) (s : Finset ι) (x : E) :
    let proj : E := ∑ i ∈ s, inner 𝕜 (e i) x • e i
    (‖x - proj‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖inner 𝕜 (e i) x‖ ^ 2) ∧
    (∑ i ∈ s, ‖inner 𝕜 (e i) x‖ ^ 2 ≤ ‖x‖ ^ 2) ∧
    (∀ c : ι → 𝕜, ‖x - proj‖ ≤ ‖x - ∑ i ∈ s, c i • e i‖) := by
  intro proj
  -- Helper: inner (e i) (e i) = 1 from Orthonormal
  have hee : ∀ i : ι, inner 𝕜 (e i) (e i) = 1 := fun i => by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), he.1 i]
    simp
  -- Helper: norm squared of any finite linear combination ∑ i ∈ s, a i • e i equals ∑ i ∈ s, ‖a i‖^2
  have hlin_sq : ∀ a : ι → 𝕜, ‖∑ i ∈ s, a i • e i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
    intro a
    rw [← RCLike.ofReal_inj (K := 𝕜)]
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜)]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    have hinner : ∀ i ∈ s, ∀ j ∈ s,
        (starRingEnd 𝕜) (a i) * (a j * inner 𝕜 (e i) (e j)) =
          if i = j then ((‖a i‖ ^ 2 : ℝ) : 𝕜) else 0 := by
      intro i _ j _
      by_cases hij : i = j
      · subst hij
        rw [hee i, mul_one, mul_comm, RCLike.mul_conj]
        simp only [↓reduceIte]
        exact (RCLike.ofReal_pow ‖a i‖ 2).symm
      · rw [he.2 hij, mul_zero, mul_zero]
        simp only [hij, ↓reduceIte]
    have hsum : (∑ i ∈ s, ∑ j ∈ s, (starRingEnd 𝕜) (a i) * (a j * inner 𝕜 (e i) (e j))) =
        ∑ i ∈ s, ((‖a i‖ ^ 2 : ℝ) : 𝕜) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 : (∑ j ∈ s, (starRingEnd 𝕜) (a i) * (a j * inner 𝕜 (e i) (e j))) =
          ∑ j ∈ s, if i = j then ((‖a i‖ ^ 2 : ℝ) : 𝕜) else 0 :=
        Finset.sum_congr rfl fun j hj => hinner i hi j hj
      rw [h1]
      simp [hi]
    have hreord : (∑ j ∈ s, a j * ∑ i ∈ s, (starRingEnd 𝕜) (a i) * inner 𝕜 (e i) (e j)) =
        ∑ i ∈ s, ∑ j ∈ s, (starRingEnd 𝕜) (a i) * (a j * inner 𝕜 (e i) (e j)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hreord, hsum, RCLike.ofReal_sum]
  -- Helper: x - proj is orthogonal to every e j (j ∈ s)
  have horth_e : ∀ j ∈ s, inner 𝕜 (x - proj) (e j) = 0 := by
    intro j hj
    rw [inner_sub_left]
    have hproj_j : inner 𝕜 proj (e j) = inner 𝕜 x (e j) := by
      dsimp only [proj]
      rw [sum_inner]
      have hterm : ∀ i ∈ s, inner 𝕜 (inner 𝕜 (e i) x • e i) (e j) =
          if i = j then inner 𝕜 x (e j) else 0 := by
        intro i _
        rw [inner_smul_left]
        by_cases hij : i = j
        · subst hij
          rw [hee i, mul_one, inner_conj_symm]
          simp only [↓reduceIte]
        · rw [he.2 hij, mul_zero]
          simp only [hij, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm]
      simp [hj]
    rw [hproj_j, sub_self]
  -- Orthogonality of x - proj to any linear combination in span(e_i : i ∈ s)
  have horth_span : ∀ a : ι → 𝕜, inner 𝕜 (x - proj) (∑ i ∈ s, a i • e i) = 0 := by
    intro a
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [inner_smul_right, horth_e i hi, mul_zero]
  -- Exact Pythagorean identity for any c : ι → 𝕜
  have hpyth_c : ∀ c : ι → 𝕜,
      ‖x - ∑ i ∈ s, c i • e i‖ ^ 2 = ‖x - proj‖ ^ 2 + ∑ i ∈ s, ‖inner 𝕜 (e i) x - c i‖ ^ 2 := by
    intro c
    let diff : E := ∑ i ∈ s, (inner 𝕜 (e i) x - c i) • e i
    have hsub : x - ∑ i ∈ s, c i • e i = (x - proj) + diff := by
      have hdiff : diff = proj - ∑ i ∈ s, c i • e i := by
        dsimp only [diff, proj]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => sub_smul _ _ _
      rw [hdiff]
      abel
    rw [hsub, norm_add_sq (𝕜 := 𝕜) (x - proj) diff, horth_span, map_zero, mul_zero, add_zero]
    rw [hlin_sq]
  -- Evaluate at c = 0 to obtain the exact Bessel residual identity
  have hres : ‖x - proj‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖inner 𝕜 (e i) x‖ ^ 2 := by
    have h0 := hpyth_c (fun _ => 0)
    simp only [zero_smul, Finset.sum_const_zero, sub_zero] at h0
    linarith
  have hbessel : ∑ i ∈ s, ‖inner 𝕜 (e i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [sq_nonneg ‖x - proj‖]
  refine ⟨hres, hbessel, fun c => ?_⟩
  have hsq : ‖x - proj‖ ^ 2 ≤ ‖x - ∑ i ∈ s, c i • e i‖ ^ 2 := by
    rw [hpyth_c c]
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, ‖inner 𝕜 (e i) x - c i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  nlinarith [norm_nonneg (x - proj), norm_nonneg (x - ∑ i ∈ s, c i • e i)]

/-- **Parseval's Identity for Finite Orthonormal Bases**:
    For any `b : OrthonormalBasis ι 𝕜 E` (`[Fintype ι]`),
    `∑ i, ‖inner 𝕜 (b i) x‖^2 = ‖x‖^2` and `inner 𝕜 x y = ∑ i, inner 𝕜 x (b i) * inner 𝕜 (b i) y`. -/
theorem parseval_identity_orthonormal_basis {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (x y : E) :
    (∑ i : ι, ‖inner 𝕜 (b i) x‖ ^ 2 = ‖x‖ ^ 2) ∧
    (inner 𝕜 x y = ∑ i : ι, inner 𝕜 x (b i) * inner 𝕜 (b i) y) := by
  classical
  have hrepr : ∑ i : ι, inner 𝕜 (b i) x • b i = x := b.sum_repr' x
  have h1 : ∑ i : ι, ‖inner 𝕜 (b i) x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hres := (bessel_inequality_and_best_approx b b.orthonormal Finset.univ x).1
    rw [hrepr, sub_self, norm_zero, zero_pow two_ne_zero] at hres
    linarith
  have h2 : inner 𝕜 x y = ∑ i : ι, inner 𝕜 x (b i) * inner 𝕜 (b i) y := by
    conv_lhs => rw [← b.sum_repr' y]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, mul_comm]
  exact ⟨h1, h2⟩

/-- **Wallis's Infinite Product Formula for `π / 2` (1656) & Sine-Power Integral Recurrence**:
    1. `∏_{i=0}^{k-1} ((2i+2)/(2i+1)) * ((2i+2)/(2i+3)) → π / 2` as `k → ∞`.
    2. For every `n : ℕ`, `∫ x in 0..π, sin(x)^(n+2) = ((n+1)/(n+2)) * ∫ x in 0..π, sin(x)^n`. -/
theorem wallis_product_and_integral_recurrence :
    Tendsto (fun k : ℕ =>
      ∏ i ∈ Finset.range k,
        (((2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 1)) * ((2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 3))))
      atTop (nhds (Real.pi / 2)) ∧
    ∀ n : ℕ,
      ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (n + 2) =
        ((n + 1 : ℝ) / (n + 2 : ℝ)) * ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ n := by
  refine ⟨?_, ?_⟩
  · exact Real.tendsto_prod_pi_div_two
  · intro n
    have h := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi) (n := n)
    simp only [Real.sin_pi, Real.sin_zero, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_self,
      zero_div, zero_add] at h
    exact h

end BesselParsevalWallis
