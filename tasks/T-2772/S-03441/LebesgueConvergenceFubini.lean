import Mathlib

/-!
# Four Pillars of Measure & Integration Theory: Fatou (1906), Monotone & Dominated Convergence, & Fubini-Tonelli (1907)

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `fatou_and_monotone_convergence`:
   - **Fatou's Lemma (1906)**: for measurable `f : ℕ → α → ENNReal`,
     `∫⁻ a, liminf (fun n => f n a) atTop ∂μ ≤ liminf (fun n => ∫⁻ a, f n a ∂μ) atTop`.
   - **Lebesgue Monotone Convergence Theorem (1906)**: for monotone measurable `f : ℕ → α → ENNReal`,
     `∫⁻ a, ⨆ n, f n a ∂μ = ⨆ n, ∫⁻ a, f n a ∂μ`.
2. `lebesgue_dominated_convergence`: **Lebesgue Dominated Convergence Theorem (1908)** —
   if `F : ℕ → α → E` are `AEStronglyMeasurable`, dominated by an integrable `bound : α → ℝ`, and
   converge a.e. to `f`, then `∫ a, F n a ∂μ → ∫ a, f a ∂μ` as `n → ∞`.
3. `fubini_tonelli_product_integration`:
   - **Tonelli's Theorem**: for measurable `f : α × β → ENNReal` on `σ`-finite product spaces,
     `∫⁻ p, f p ∂(μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν`.
   - **Fubini's Theorem**: for integrable `f : α × β → E` on `σ`-finite product spaces,
     `∫ p, f p ∂(μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ = ∫ y, ∫ x, f (x, y) ∂μ ∂ν`.
-/

namespace LebesgueConvergenceFubini

open MeasureTheory Filter Topology

/-- **Fatou's Lemma & Lebesgue Monotone Convergence Theorem (1906)** for `ENNReal`-valued
    measurable functions on any measure space `(α, μ)`. -/
theorem fatou_and_monotone_convergence {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    (∀ f : ℕ → α → ENNReal, (∀ n, AEMeasurable (f n) μ) →
      ∫⁻ a, liminf (fun n => f n a) atTop ∂μ ≤ liminf (fun n => ∫⁻ a, f n a ∂μ) atTop) ∧
    (∀ f : ℕ → α → ENNReal, (∀ n, Measurable (f n)) → Monotone f →
      ∫⁻ a, ⨆ n, f n a ∂μ = ⨆ n, ∫⁻ a, f n a ∂μ) :=
  ⟨fun f hf => lintegral_liminf_le' hf, fun f hf hmono => lintegral_iSup hf hmono⟩

/-- **Lebesgue Dominated Convergence Theorem (1908)** for Bochner integrals in any Banach space `E`. -/
theorem lebesgue_dominated_convergence {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℕ → α → E) (f : α → E) (bound : α → ℝ)
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hbound_int : Integrable bound μ)
    (hdom : ∀ n, ∀ᵐ a ∂μ, ‖F n a‖ ≤ bound a)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (nhds (f a))) :
    Tendsto (fun n => ∫ a, F n a ∂μ) atTop (nhds (∫ a, f a ∂μ)) :=
  tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hdom hlim

/-- **Tonelli & Fubini Product Integration Theorems (1907)** on `σ`-finite measure spaces `(α, μ)`
    and `(β, ν)`. -/
theorem fubini_tonelli_product_integration {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    (∀ f : α × β → ENNReal, AEMeasurable f (μ.prod ν) →
      (∫⁻ p, f p ∂(μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ) ∧
      (∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν)) ∧
    (∀ f : α × β → E, Integrable f (μ.prod ν) →
      (∫ p, f p ∂(μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ) ∧
      (∫ x, ∫ y, f (x, y) ∂ν ∂μ = ∫ y, ∫ x, f (x, y) ∂μ ∂ν)) :=
  ⟨fun f hf => ⟨lintegral_prod f hf, lintegral_lintegral_swap hf⟩,
   fun f hf => ⟨integral_prod f hf, integral_integral_swap hf⟩⟩

end LebesgueConvergenceFubini
