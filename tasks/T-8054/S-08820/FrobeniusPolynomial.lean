import Mathlib

/-!
# T-8054 companion: Frobenius polynomial `X^q - X` over finite fields and `ZMod p`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for a finite field `K` of
cardinality `q = Fintype.card K`:

1. `frobPoly_monic`: `X^q - X` is monic;
2. `frobPoly_natDegree`: `natDegree (X^q - X) = q`;
3. `frobPoly_roots`: the root multiset is `Finset.univ.val`, i.e. all
   elements of `K`;
4. `frobPoly_eq_prod`: exact factorization
   `X^q - X = ∏ a : K, (X - C a)`;
5. `frobPoly_eval_eq_zero`: `(X^q - X).eval a = 0` for every `a : K`;
6. `zmod_frobPoly_eq_prod`, `zmod_frobPoly_roots`, and
   `zmod_frobPoly_eval_eq_zero`: the `ZMod p` specialization
   `X^p - X = ∏ a : ZMod p, (X - C a)` with full root-set equality and
   evaluation vanishing.
-/

namespace FrobeniusPolynomial

open Polynomial

section FiniteFieldK

variable (K : Type*) [Field K] [Fintype K]

/-- The Frobenius polynomial `X^q - X` where `q = #K`. -/
noncomputable def frobPoly : K[X] :=
  X ^ Fintype.card K - X

/-- **Monicity**: `X^q - X` is monic over any finite field `K`. -/
theorem frobPoly_monic : (frobPoly K).Monic := by
  classical
  dsimp only [frobPoly]
  apply monic_X_pow_sub
  simpa using (Fintype.one_lt_card : 1 < Fintype.card K)

/-- **Exact degree**: `natDegree (X^q - X) = q`. -/
theorem frobPoly_natDegree : (frobPoly K).natDegree = Fintype.card K := by
  classical
  dsimp only [frobPoly]
  exact natDegree_X_pow_sub_X Fintype.one_lt_card

/-- **Full root multiset**: the roots of `X^q - X` are all elements of `K`. -/
theorem frobPoly_roots : (frobPoly K).roots = (Finset.univ : Finset K).val := by
  classical
  dsimp only [frobPoly]
  exact FiniteField.roots_X_pow_card_sub_X K

/-- **Exact factorization**:
`X^q - X = ∏ a : K, (X - C a)`. -/
theorem frobPoly_eq_prod : frobPoly K = ∏ a : K, (X - C a) := by
  classical
  have hsplits : (frobPoly K).Splits := by
    rw [splits_iff_card_roots, frobPoly_roots, Finset.card_val,
      Finset.card_univ, frobPoly_natDegree]
  have heq := hsplits.eq_prod_roots_of_monic (frobPoly_monic K)
  rw [heq, frobPoly_roots]
  exact (Finset.prod_eq_multiset_prod (Finset.univ : Finset K)
    (fun a : K => X - C a)).symm

/-- **Evaluation vanishes on every field element**:
`(X^q - X).eval a = 0` for all `a : K`. -/
theorem frobPoly_eval_eq_zero (a : K) : (frobPoly K).eval a = 0 := by
  dsimp only [frobPoly]
  rw [eval_sub, eval_pow, eval_X]
  exact sub_eq_zero.mpr (FiniteField.pow_card a)

/-- Root membership criterion: `a` is a root of `X^q - X` iff `a ∈ K`
(trivially every `a` is a root), expressed via `IsRoot`. -/
theorem frobPoly_isRoot (a : K) : (frobPoly K).IsRoot a := by
  rw [IsRoot.def, frobPoly_eval_eq_zero]

/-- **Root-set equality**: the roots of `X^q - X` as a finset are all of `K`. -/
theorem frobPoly_roots_toFinset [DecidableEq K] :
    (frobPoly K).roots.toFinset = (Finset.univ : Finset K) := by
  classical
  rw [frobPoly_roots]
  exact Finset.val_toFinset (Finset.univ : Finset K)

end FiniteFieldK

section PrimeField

variable {p : ℕ} [Fact p.Prime]

/-- **`ZMod p` specialization**: `X^p - X = ∏ a : ZMod p, (X - C a)`. -/
theorem zmod_frobPoly_eq_prod :
    (X ^ p - X : Polynomial (ZMod p)) =
      ∏ a : ZMod p, (X - Polynomial.C a) := by
  classical
  simpa only [frobPoly, ZMod.card p] using frobPoly_eq_prod (ZMod p)

/-- `ZMod p` root multiset equals all elements of `ZMod p`. -/
theorem zmod_frobPoly_roots :
    (X ^ p - X : Polynomial (ZMod p)).roots =
      (Finset.univ : Finset (ZMod p)).val := by
  classical
  simpa only [frobPoly, ZMod.card p] using frobPoly_roots (ZMod p)

/-- Evaluation of `X^p - X` vanishes on every `a : ZMod p`. -/
theorem zmod_frobPoly_eval_eq_zero (a : ZMod p) :
    (X ^ p - X : Polynomial (ZMod p)).eval a = 0 := by
  rw [eval_sub, eval_pow, eval_X]
  exact sub_eq_zero.mpr (ZMod.pow_card a)

/-- Monicity and exact degree for the prime-field specialization. -/
theorem zmod_frobPoly_monic_natDegree :
    (X ^ p - X : Polynomial (ZMod p)).Monic ∧
      (X ^ p - X : Polynomial (ZMod p)).natDegree = p := by
  classical
  simpa only [frobPoly, ZMod.card p] using
    And.intro (frobPoly_monic (ZMod p)) (frobPoly_natDegree (ZMod p))

end PrimeField

end FrobeniusPolynomial
