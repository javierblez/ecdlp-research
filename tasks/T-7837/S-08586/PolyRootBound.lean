import Mathlib

/-!
# T-7837: Polynomial Root Bound, Finite Root Set, and Zero-Polynomial Criterion over `ZMod p`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) for prime `p` (`[Fact (Nat.Prime p)]`)
and polynomials `P : (ZMod p)[X]` (together with general-field counterparts over any `[Field F]`):

1. **Distinct root finset & multiplicity root bounds**:
   - `rootFinset P := Finset.univ.filter (fun x : ZMod p => P.IsRoot x)`.
   - `rootFinset_eq_roots_toFinset`: for `P ≠ 0`, `rootFinset P = P.roots.toFinset`.
   - `card_rootFinset_le_natDegree`: `(rootFinset P).card ≤ P.natDegree` for `P ≠ 0`.
   - `card_roots_le_natDegree`: `P.roots.card ≤ P.natDegree` for `P ≠ 0`.
   - `card_rootFinset_le_degree` & `card_roots_le_degree`:
     `((rootFinset P).card : WithBot ℕ) ≤ P.degree` and `(P.roots.card : WithBot ℕ) ≤ P.degree`.
2. **Root-set finiteness**:
   - `rootSet_finite_zmod`: `Set.Finite {x : ZMod p | P.IsRoot x}`.
   - `rootSet_finite_field`: over any `[Field F]`, `P ≠ 0 → Set.Finite {x : F | P.IsRoot x}`.
3. **Zero-polynomial criteria**:
   - `eq_zero_of_infinite_rootSet_zmod`: `Set.Infinite {x : ZMod p | P.IsRoot x} → P = 0`.
   - `eq_zero_of_infinite_rootSet_field`: over any `[Field F]`, `Set.Infinite {x : F | P.IsRoot x} → P = 0`.
   - `eq_zero_of_natDegree_lt_card_rootFinset`: `P.natDegree < (rootFinset P).card → P = 0`.
   - `eq_zero_of_all_roots_of_natDegree_lt`: `P.natDegree < p → (∀ x : ZMod p, P.IsRoot x) → P = 0`.
   - `poly_eq_of_natDegree_lt_of_eval_eq`: two polynomials of degree `< p` with identical
     evaluations on `ZMod p` are equal.
-/

open Polynomial

namespace PolyRootBound

section ZModPrime

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Distinct root finset `{x : ZMod p | P.IsRoot x}` of `P : (ZMod p)[X]`. -/
noncomputable def rootFinset (P : (ZMod p)[X]) : Finset (ZMod p) :=
  Finset.univ.filter (fun x : ZMod p => P.IsRoot x)

lemma mem_rootFinset_iff (P : (ZMod p)[X]) (x : ZMod p) :
    x ∈ rootFinset P ↔ P.IsRoot x := by
  simp [rootFinset]

/-- For nonzero `P : (ZMod p)[X]`, the distinct root finset equals `P.roots.toFinset`. -/
theorem rootFinset_eq_roots_toFinset {P : (ZMod p)[X]} (hP : P ≠ 0) :
    rootFinset P = P.roots.toFinset := by
  ext x
  simp [rootFinset, mem_roots hP]

/-- Multiset root-count bound: `P.roots.card ≤ P.natDegree` for nonzero `P : (ZMod p)[X]`. -/
theorem card_roots_le_natDegree {P : (ZMod p)[X]} (_hP : P ≠ 0) :
    P.roots.card ≤ P.natDegree :=
  card_roots' P

/-- Distinct root-finset bound by `natDegree`: `(rootFinset P).card ≤ P.natDegree` for `P ≠ 0`. -/
theorem card_rootFinset_le_natDegree {P : (ZMod p)[X]} (hP : P ≠ 0) :
    (rootFinset P).card ≤ P.natDegree := by
  rw [rootFinset_eq_roots_toFinset hP]
  exact le_trans (Multiset.toFinset_card_le _) (card_roots' P)

/-- Multiset root-count bound by `degree`: `(P.roots.card : WithBot ℕ) ≤ P.degree` for `P ≠ 0`. -/
theorem card_roots_le_degree {P : (ZMod p)[X]} (hP : P ≠ 0) :
    (P.roots.card : WithBot ℕ) ≤ P.degree := by
  rw [degree_eq_natDegree hP]
  exact WithBot.coe_le_coe.mpr (card_roots' P)

/-- Distinct root-finset bound by `degree`: `((rootFinset P).card : WithBot ℕ) ≤ P.degree` for `P ≠ 0`. -/
theorem card_rootFinset_le_degree {P : (ZMod p)[X]} (hP : P ≠ 0) :
    ((rootFinset P).card : WithBot ℕ) ≤ P.degree := by
  rw [degree_eq_natDegree hP]
  exact WithBot.coe_le_coe.mpr (card_rootFinset_le_natDegree hP)

/-- Finiteness of the root set `{x : ZMod p | P.IsRoot x}`. -/
theorem rootSet_finite_zmod (P : (ZMod p)[X]) :
    Set.Finite {x : ZMod p | P.IsRoot x} :=
  Set.toFinite _

/-- Zero-polynomial criterion over `ZMod p`: an infinite root set forces `P = 0`. -/
theorem eq_zero_of_infinite_rootSet_zmod (P : (ZMod p)[X])
    (hinf : Set.Infinite {x : ZMod p | P.IsRoot x}) :
    P = 0 :=
  absurd (rootSet_finite_zmod P) hinf

/-- Sharp finite zero-polynomial criterion over `ZMod p`: strictly more than `P.natDegree`
distinct roots forces `P = 0`. -/
theorem eq_zero_of_natDegree_lt_card_rootFinset (P : (ZMod p)[X])
    (hlt : P.natDegree < (rootFinset P).card) :
    P = 0 := by
  by_contra hP
  have hle := card_rootFinset_le_natDegree hP
  omega

/-- A polynomial over `ZMod p` of `natDegree < p` that vanishes at every point of `ZMod p` is `0`. -/
theorem eq_zero_of_all_roots_of_natDegree_lt (P : (ZMod p)[X])
    (hdeg : P.natDegree < p) (hvan : ∀ x : ZMod p, P.IsRoot x) :
    P = 0 := by
  apply eq_zero_of_natDegree_lt_card_rootFinset P
  have hfull : rootFinset P = Finset.univ := by
    ext x
    simp only [rootFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hvan x
  rw [hfull, Finset.card_univ, ZMod.card]
  exact hdeg

/-- Uniqueness of low-degree interpolation over `ZMod p`: two polynomials of `natDegree < p`
with equal evaluations on all of `ZMod p` are equal. -/
theorem poly_eq_of_natDegree_lt_of_eval_eq {P Q : (ZMod p)[X]}
    (hP : P.natDegree < p) (hQ : Q.natDegree < p)
    (heval : ∀ x : ZMod p, P.eval x = Q.eval x) :
    P = Q := by
  have hsub_deg : (P - Q).natDegree < p :=
    lt_of_le_of_lt (natDegree_sub_le P Q) (max_lt hP hQ)
  have hsub_van : ∀ x : ZMod p, (P - Q).IsRoot x := by
    intro x
    rw [IsRoot, eval_sub, heval x, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_all_roots_of_natDegree_lt (P - Q) hsub_deg hsub_van)

end ZModPrime

section GeneralField

variable {F : Type*} [Field F] [DecidableEq F]

/-- Over any field `F`, every nonzero polynomial `P : F[X]` has a finite root set. -/
theorem rootSet_finite_field {P : F[X]} (hP : P ≠ 0) :
    Set.Finite {x : F | P.IsRoot x} := by
  have heq : {x : F | P.IsRoot x} = (P.roots.toFinset : Set F) := by
    ext x
    simp [mem_roots hP]
  rw [heq]
  exact Finset.finite_toSet _

/-- Over any field `F`, an infinite root set forces `P = 0`. -/
theorem eq_zero_of_infinite_rootSet_field (P : F[X])
    (hinf : Set.Infinite {x : F | P.IsRoot x}) :
    P = 0 := by
  by_contra hP
  exact hinf (rootSet_finite_field hP)

end GeneralField

end PolyRootBound
