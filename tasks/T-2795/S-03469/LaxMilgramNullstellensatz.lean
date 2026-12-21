import Mathlib

/-!
# Lax-Milgram Theorem (1954) & Hilbert's Nullstellensatz (1893)

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `lax_milgram_coercive_bilin`: **Lax-Milgram Theorem (1954)** — on any real Hilbert space `V`,
   every coercive continuous bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ` induces a continuous linear
   equivalence `V ≃L[ℝ] V`, so for every `v : V` there exists a UNIQUE `u : V` with
   `∀ w : V, B u w = inner ℝ v w`.
2. `hilbert_nullstellensatz`: **Hilbert's Nullstellensatz (1893)** — over any algebraically closed
   field `k` and finite variable type `σ`, for every ideal `I : Ideal (MvPolynomial σ k)`,
   `MvPolynomial.vanishingIdeal (MvPolynomial.zeroLocus I) = I.radical`, and `I = ⊤` iff
   `MvPolynomial.zeroLocus I = ∅` (Weak Nullstellensatz).
-/

namespace LaxMilgramNullstellensatz

open scoped RealInnerProductSpace

/-- **Lax-Milgram Theorem (1954)**:
    For every real Hilbert space `V` and every coercive continuous bilinear form
    `B : V →L[ℝ] V →L[ℝ] ℝ`:
    1. There exists a continuous linear equivalence `e : V ≃L[ℝ] V` with `∀ u w, inner ℝ (e u) w = B u w`.
    2. For every `v : V` there exists a UNIQUE `u : V` such that `∀ w : V, B u w = inner ℝ v w`. -/
theorem lax_milgram_coercive_bilin {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) :
    (∃ e : V ≃L[ℝ] V, ∀ u w : V, inner ℝ (e u) w = B u w) ∧
    (∀ v : V, ∃! u : V, ∀ w : V, B u w = inner ℝ v w) := by
  let e : V ≃L[ℝ] V := hB.continuousLinearEquivOfBilin
  have he : ∀ u w : V, inner ℝ (e u) w = B u w := fun u w =>
    hB.continuousLinearEquivOfBilin_apply u w
  refine ⟨⟨e, he⟩, fun v => ?_⟩
  refine ⟨e.symm v, fun w => ?_, fun u' hu' => ?_⟩
  · rw [← he (e.symm v) w, e.apply_symm_apply v]
  · have hzero : inner ℝ (e u' - v) (e u' - v) = 0 := by
      rw [inner_sub_left, he u' (e u' - v), hu' (e u' - v), sub_self]
    have heq : e u' = v := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
    exact e.injective (heq.trans (e.apply_symm_apply v).symm)

/-- **Hilbert's Strong & Weak Nullstellensatz (1893)**:
    Over any algebraically closed field `k` and finite variable set `σ`, for every ideal
    `I : Ideal (MvPolynomial σ k)`:
    1. **Strong Nullstellensatz**: `vanishingIdeal (zeroLocus I) = I.radical`.
    2. **Weak Nullstellensatz**: `zeroLocus I = ∅ ↔ I = ⊤`. -/
theorem hilbert_nullstellensatz {k σ : Type*} [Field k] [IsAlgClosed k] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) :
    MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k I) = I.radical ∧
    (MvPolynomial.zeroLocus k I = ∅ ↔ I = ⊤) := by
  have hstrong : MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k I) = I.radical :=
    MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I
  refine ⟨hstrong, ?_⟩
  constructor
  · intro hempty
    have htop : MvPolynomial.vanishingIdeal k (∅ : Set (σ → k)) = ⊤ := by
      ext p
      simp only [Submodule.mem_top, iff_true]
      intro x hx
      exact False.elim hx
    have hrad : I.radical = ⊤ := by
      rw [← hstrong, hempty, htop]
    exact Ideal.radical_eq_top.mp hrad
  · intro hI
    subst hI
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h1 : (1 : MvPolynomial σ k) ∈ (⊤ : Ideal (MvPolynomial σ k)) := Submodule.mem_top
    have hev := hx 1 h1
    simp at hev

end LaxMilgramNullstellensatz
