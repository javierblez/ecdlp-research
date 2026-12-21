import Mathlib

/-!
# Hilbert's Basis Theorem (1890), Nakayama's Lemma (1951), & Banach Fixed-Point Theorem (1922)
# in Standalone Lean 4 + Mathlib

Machine-checked formalization of three cornerstone theorems in commutative algebra (underpinning
polynomial ideals and Gröbner bases) and metric fixed-point analysis:

1. **Hilbert's Basis Theorem (1890)** (`hilbert_basis_univariate_and_multivariate`):
   for ANY commutative Noetherian ring `R` and ANY `n : ℕ`:
   - `Polynomial R` is Noetherian (`IsNoetherianRing (Polynomial R)`),
   - `MvPolynomial (Fin n) R` is Noetherian (`IsNoetherianRing (MvPolynomial (Fin n) R)`), AND
   - every ideal `I : Ideal (MvPolynomial (Fin n) R)` is finitely generated (`I.FG`)!

2. **Nakayama's Lemma (1951)** (`nakayama_lemma_suite`):
   for ANY commutative ring `R`, module `M`, ideal `I ≤ Ideal.jacobson ⊥`, and finitely generated
   submodule `N : Submodule R M`:
   - if `N ≤ I • N`, then `N = ⊥`, AND
   - for any submodule `S : Submodule R M`, if `N ≤ S ⊔ I • N`, then `N ≤ S`!

3. **Banach Contraction Mapping Theorem (1922)** (`banach_contraction_fixed_point`):
   on ANY complete metric space `α`, for ANY contraction `f : α → α` with constant `K < 1`
   (`ContractingWith K f`) and ANY starting point `x0 : α`:
   - there exists a **UNIQUE** fixed point `xstar : α` with `f xstar = xstar`, AND
   - for every `n : ℕ`, the iterate `f^[n] x0` obeys the exact a priori geometric error bound
     `dist (f^[n] x0) xstar ≤ dist x0 (f x0) * (K : ℝ) ^ n / (1 - K)`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace HilbertNakayamaBanach

/-! ### Section 1: Hilbert's Basis Theorem (1890) -/

/-- **Hilbert's Basis Theorem (Univariate & Multivariate Finite Generation)**:
    over ANY commutative Noetherian ring `R`, both `Polynomial R` and `MvPolynomial (Fin n) R`
    are Noetherian rings, and EVERY ideal `I : Ideal (MvPolynomial (Fin n) R)` is finitely
    generated (`I.FG`)! -/
theorem hilbert_basis_univariate_and_multivariate (R : Type*) [CommRing R] [IsNoetherianRing R]
    (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R)) :
    IsNoetherianRing (Polynomial R) ∧
    IsNoetherianRing (MvPolynomial (Fin n) R) ∧
    I.FG := by
  have h1 : IsNoetherianRing (Polynomial R) := inferInstance
  have h2 : IsNoetherianRing (MvPolynomial (Fin n) R) := inferInstance
  exact ⟨h1, h2, IsNoetherian.noetherian I⟩

/-! ### Section 2: Nakayama's Lemma (1951) -/

/-- **Nakayama's Lemma (1951, Both Classical Forms)**:
    for ANY commutative ring `R`, module `M`, ideal `I ≤ Ideal.jacobson ⊥`, and finitely generated
    submodule `N : Submodule R M` (`N.FG`):
    1. `N ≤ I • N → N = ⊥`, AND
    2. `∀ S : Submodule R M, N ≤ S ⊔ I • N → N ≤ S`! -/
theorem nakayama_lemma_suite {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (N : Submodule R M) (hN : N.FG) (hI : I ≤ Ring.jacobson R) :
    (N ≤ I • N → N = ⊥) ∧
    (∀ S : Submodule R M, N ≤ S ⊔ I • N → N ≤ S) := by
  refine ⟨fun hle => Submodule.eq_bot_of_le_smul_of_le_jacobson I N hN hle hI, fun S hle => ?_⟩
  exact Submodule.le_of_le_smul_of_le_jacobson hN hI hle

/-! ### Section 3: Banach Contraction Mapping Fixed-Point Theorem (1922) -/

/-- **Banach Contraction Mapping Theorem (1922)**:
    on ANY complete metric space `α`, for ANY contraction `f : α → α` (`ContractingWith K f`)
    and ANY starting point `x0 : α`:
    1. there exists a **UNIQUE** fixed point `xstar : α` (`f xstar = xstar`), AND
    2. every iterate satisfies the a priori geometric contraction error bound
       `dist (f^[n] x0) xstar ≤ dist x0 (f x0) * (K : ℝ) ^ n / (1 - (K : ℝ))`! -/
theorem banach_contraction_fixed_point {α : Type*} [MetricSpace α] [CompleteSpace α]
    {K : NNReal} {f : α → α} (hf : ContractingWith K f) (x0 : α) :
    ∃! xstar : α, Function.IsFixedPt f xstar ∧
      ∀ n : ℕ, dist (f^[n] x0) xstar ≤ dist x0 (f x0) * (K : ℝ) ^ n / (1 - (K : ℝ)) := by
  have : Nonempty α := ⟨x0⟩
  let xstar := hf.fixedPoint f
  have hfix : Function.IsFixedPt f xstar := hf.fixedPoint_isFixedPt
  have hdist : ∀ n : ℕ, dist (f^[n] x0) xstar ≤ dist x0 (f x0) * (K : ℝ) ^ n / (1 - (K : ℝ)) :=
    fun n => hf.apriori_dist_iterate_fixedPoint_le x0 n
  refine ⟨xstar, ⟨hfix, hdist⟩, ?_⟩
  rintro y ⟨hy_fix, _⟩
  exact hf.fixedPoint_unique hy_fix

end HilbertNakayamaBanach
