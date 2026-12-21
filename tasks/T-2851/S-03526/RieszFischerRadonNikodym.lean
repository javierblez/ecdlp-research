import Mathlib

/-!
# Riesz-Fischer L^p Completeness (1907), Radon-Nikodym & Lebesgue Decomposition (1913/1930),
# & Scheffe's L^1 Convergence Lemma (1947)

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `riesz_fischer_lp_complete`: **Riesz-Fischer Theorem (1907)** — for every measure space `(α, μ)`,
   Banach space `E`, and exponent `p : ℝ≥0∞`, `MeasureTheory.Lp E p μ` is complete: every Cauchy
   sequence in `L^p(μ; E)` converges in `L^p`-norm to an element of `L^p(μ; E)`.
2. `radon_nikodym_lebesgue_decomposition`: **Lebesgue Decomposition & Radon-Nikodym Theorem (1913/1930)** —
   for any `σ`-finite measures `μ, ν`, `μ` decomposes canonically into `μ.singularPart ν + ν.withDensity (μ.rnDeriv ν)`
   with `μ.singularPart ν ⊥ₘ ν`; whenever `μ ≪ ν`, `ν.withDensity (μ.rnDeriv ν) = μ` with measurable
   Radon-Nikodym derivative `μ.rnDeriv ν`.
3. `scheffe_l1_convergence`: **Scheffe's Lemma (1947)** (proved 100% from scratch) — if nonnegative
   integrable functions `f_n` converge a.e. to a nonnegative integrable function `f` and
   `∫ f_n dμ → ∫ f dμ`, then `∫ |f_n - f| dμ → 0` (strong `L^1` convergence!).
-/

namespace RieszFischerRadonNikodym

open MeasureTheory Filter Topology
open scoped ENNReal

/-- **Riesz-Fischer Theorem (1907)**:
    For every measure space `(α, μ)`, Banach space `E`, and `p : ℝ≥0∞`, `L^p(μ; E)` is complete:
    every Cauchy sequence converges in `L^p` to a limit in `L^p(μ; E)`. -/
theorem riesz_fischer_lp_complete {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [CompleteSpace E] (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (MeasureTheory.Lp E p μ) ∧
    ∀ u : ℕ → MeasureTheory.Lp E p μ, CauchySeq u →
      ∃ f : MeasureTheory.Lp E p μ, Tendsto u atTop (nhds f) := by
  have hcomp : CompleteSpace (MeasureTheory.Lp E p μ) := inferInstance
  exact ⟨hcomp, fun u hu => cauchySeq_tendsto_of_complete hu⟩

/-- **Lebesgue Decomposition & Radon-Nikodym Theorem (1913/1930)**:
    For any `σ`-finite measures `μ, ν` on a measurable space `α`:
    1. `μ.singularPart ν ⊥ₘ ν` and `μ.singularPart ν + ν.withDensity (μ.rnDeriv ν) = μ`.
    2. If `μ ≪ ν`, then `ν.withDensity (μ.rnDeriv ν) = μ` and `Measurable (μ.rnDeriv ν)`. -/
theorem radon_nikodym_lebesgue_decomposition {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    (Measure.MutuallySingular (μ.singularPart ν) ν ∧
     μ.singularPart ν + ν.withDensity (μ.rnDeriv ν) = μ) ∧
    (μ ≪ ν → ν.withDensity (μ.rnDeriv ν) = μ ∧ Measurable (μ.rnDeriv ν)) :=
  ⟨⟨Measure.mutuallySingular_singularPart μ ν, Measure.singularPart_add_rnDeriv μ ν⟩,
   fun hac => ⟨Measure.withDensity_rnDeriv_eq μ ν hac, Measure.measurable_rnDeriv μ ν⟩⟩

private lemma abs_sub_eq_add_sub_two_min (a b : ℝ) :
    |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

/-- **Scheffe's Lemma (1947)** (proved 100% from scratch):
    If nonnegative `L^1` functions `f_n` converge a.e. to a nonnegative `L^1` function `f` and
    `∫ f_n dμ → ∫ f dμ`, then `f_n → f` in `L^1`, i.e., `∫ |f_n - f| dμ → 0`. -/
theorem scheffe_l1_convergence {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f_n : ℕ → α → ℝ) (f : α → ℝ)
    (hf_int : Integrable f μ)
    (hfn_int : ∀ n, Integrable (f_n n) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hfn_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f_n n x)
    (hae_lim : ∀ᵐ x ∂μ, Tendsto (fun n => f_n n x) atTop (nhds (f x)))
    (hint_lim : Tendsto (fun n => ∫ x, f_n n x ∂μ) atTop (nhds (∫ x, f x ∂μ))) :
    Tendsto (fun n => ∫ x, |f_n n x - f x| ∂μ) atTop (nhds 0) := by
  let g : ℕ → α → ℝ := fun n x => min (f_n n x) (f x)
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) μ := fun n =>
    (hfn_int n).aestronglyMeasurable.inf hf_int.aestronglyMeasurable
  have hg_bound : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ f x := by
    intro n
    filter_upwards [hfn_nn n, hf_nn] with x h1 h2
    have hgnn : 0 ≤ g n x := le_min h1 h2
    have hgle : g n x ≤ f x := min_le_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg hgnn]
    exact hgle
  have hg_int : ∀ n, Integrable (g n) μ := fun n =>
    hf_int.mono' (hg_meas n) (hg_bound n)
  have hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (nhds (f x)) := by
    filter_upwards [hae_lim] with x hx
    simpa only [g, min_self] using hx.min (tendsto_const_nhds (x := f x))
  have hg_int_lim : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (nhds (∫ x, f x ∂μ)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence f hg_meas hf_int hg_bound hg_lim
  have heq : ∀ n, (∫ x, |f_n n x - f x| ∂μ) =
      (∫ x, f_n n x ∂μ) + (∫ x, f x ∂μ) - 2 * (∫ x, g n x ∂μ) := by
    intro n
    have hpt : (fun x => |f_n n x - f x|) = fun x => (f_n n x + f x) - 2 * g n x := by
      ext x
      exact abs_sub_eq_add_sub_two_min (f_n n x) (f x)
    rw [hpt,
      integral_sub (f := fun x => f_n n x + f x) (g := fun x => 2 * g n x)
        ((hfn_int n).add hf_int) ((hg_int n).const_mul 2),
      integral_add (hfn_int n) hf_int, integral_const_mul]
  have hlim_rhs : Tendsto (fun n => (∫ x, f_n n x ∂μ) + (∫ x, f x ∂μ) - 2 * (∫ x, g n x ∂μ))
      atTop (nhds 0) := by
    have h1 := (hint_lim.add (tendsto_const_nhds (x := ∫ x, f x ∂μ))).sub (hg_int_lim.const_mul 2)
    have h0 : (∫ x, f x ∂μ) + (∫ x, f x ∂μ) - 2 * (∫ x, f x ∂μ) = 0 := by ring
    rwa [h0] at h1
  simpa only [heq] using hlim_rhs

end RieszFischerRadonNikodym
