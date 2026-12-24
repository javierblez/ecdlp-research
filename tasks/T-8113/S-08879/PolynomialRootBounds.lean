import Mathlib

/-!
# T-8113 companion: polynomial root factor theorem, root-set degree bound, and nonzero evaluation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) over a field `F`:

1. `root_iff_X_sub_C_dvd`: `f.IsRoot a ↔ (X - C a) ∣ f`;
2. `prod_X_sub_C_dvd_of_roots`: for a finite set `s` of roots of `f`,
   `∏ a ∈ s, (X - C a) ∣ f`;
3. `card_root_set_le_natDegree`: for nonzero `f` and a finite set `s` of roots,
   `s.card ≤ f.natDegree`;
4. `exists_eval_ne_zero_of_card_gt_natDegree`: if `f ≠ 0` and `s.card > f.natDegree`,
   then some `a ∈ s` has `f.eval a ≠ 0`;
5. `finite_isRoot_set`: for nonzero `f`, the set `{x | f.IsRoot x}` is finite.
-/

namespace PolynomialRootBounds

open Polynomial

section FieldRoots

variable {F : Type*} [Field F]

/-- **Root-factor theorem**: `a` is a root of `f` iff `X - C a` divides `f`. -/
theorem root_iff_X_sub_C_dvd (f : Polynomial F) (a : F) :
    f.IsRoot a ↔ (X - C a) ∣ f :=
  Polynomial.dvd_iff_isRoot.symm

/-- **Finite root product divides** `f`: the product of `(X - C a)` over a
finite set `s` of roots of `f` divides `f`. -/
theorem prod_X_sub_C_dvd_of_roots (f : Polynomial F) (s : Finset F)
    (h : ∀ a ∈ s, f.IsRoot a) :
    (s.prod fun a => X - C a) ∣ f := by
  classical
  by_cases hf : f = 0
  · simp [hf]
  have hle : s.val ≤ f.roots := by
    rw [Multiset.le_iff_subset (Finset.nodup s)]
    intro a ha
    have has : a ∈ s := by simpa using ha
    rw [Polynomial.mem_roots hf]
    exact h a has
  have hmul : (s.val.map fun a => X - C a).prod ∣ f :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hf s.val).mpr hle
  rw [Finset.prod_eq_multiset_prod]
  exact hmul

/-- **Root-set degree bound**: a finite set `s` of roots of a nonzero
polynomial `f` has cardinality at most `f.natDegree`. -/
theorem card_root_set_le_natDegree (f : Polynomial F) (hf : f ≠ 0)
    (s : Finset F) (h : ∀ a ∈ s, f.IsRoot a) :
    s.card ≤ f.natDegree := by
  classical
  have hsub : s.val ⊆ f.roots := by
    intro a ha
    have has : a ∈ s := by simpa using ha
    rw [Polynomial.mem_roots hf]
    exact h a has
  exact Polynomial.card_le_degree_of_subset_roots hsub

/-- **Nonzero evaluation away from roots**: if `f ≠ 0` and a finite set `s`
has more elements than `f.natDegree`, then some `a ∈ s` satisfies
`f.eval a ≠ 0`. -/
theorem exists_eval_ne_zero_of_card_gt_natDegree (f : Polynomial F) (hf : f ≠ 0)
    (s : Finset F) (hcard : f.natDegree < s.card) :
    ∃ a ∈ s, f.eval a ≠ 0 := by
  classical
  by_contra hcontra
  have hall : ∀ a ∈ s, f.IsRoot a := by
    intro a ha
    rw [IsRoot.def]
    by_contra hne
    exact hcontra ⟨a, ha, hne⟩
  have hle := card_root_set_le_natDegree f hf s hall
  omega

/-- **Finiteness of the root set**: a nonzero polynomial has finitely many roots. -/
theorem finite_isRoot_set (f : Polynomial F) (hf : f ≠ 0) :
    {x : F | f.IsRoot x}.Finite :=
  Polynomial.finite_setOfPred_isRoot hf

end FieldRoots

end PolynomialRootBounds
