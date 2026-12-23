import Mathlib

open scoped Classical

namespace FiniteGroupOddSum

section Abstract

variable {G M : Type*} [AddCommGroup G] [AddCommGroup M] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- If `f` is odd (`f(-x)=-f(x)`) on a finite additive commutative group and
vanishes at self-inverse elements, then its total sum is zero. -/
theorem sum_neg_eq_zero (f : G → M) (hf : ∀ x, f (-x) = -f x)
    (h2 : ∀ x, x = -x → f x = 0) : ∑ x : G, f x = 0 := by
  classical
  refine Finset.sum_ninvolution (s := Finset.univ) (f := f) (g := fun x => -x) ?_ ?_ ?_ ?_
  · intro a
    rw [hf a]
    exact add_neg_cancel (f a)
  · intro a ha hga
    exact ha (h2 a hga.symm)
  · intro a
    exact Finset.mem_univ _
  · intro a
    exact neg_neg a

omit [Fintype G] [DecidableEq G] in
/-- The subset version: a finite negation-closed subset on which `f` is odd
and vanishes at self-inverse elements has zero sum. -/
theorem sum_subset_neg_eq_zero (S : Finset G) (hS : ∀ x ∈ S, -x ∈ S) (f : G → M)
    (hf : ∀ x ∈ S, f (-x) = -f x) (h2 : ∀ x ∈ S, x = -x → f x = 0) :
    ∑ x ∈ S, f x = 0 := by
  classical
  refine Finset.sum_involution (s := S) (f := f) (g := fun x _ => -x) ?_ ?_ ?_ ?_
  · intro a ha
    rw [hf a ha]
    exact add_neg_cancel (f a)
  · intro a ha hfa hga
    exact hfa (h2 a ha hga.symm)
  · intro a ha
    exact hS a ha
  · intro a ha
    exact neg_neg a

omit [DecidableEq G] in
/-- An odd `ZMod p`-valued function on a finite additive commutative group
sums to zero. -/
theorem sum_neg_eq_zero_zmod {p : ℕ} (f : G → ZMod p)
    (hf : ∀ x, f (-x) = -f x) (h2 : ∀ x, x = -x → f x = 0) : ∑ x : G, f x = 0 :=
  sum_neg_eq_zero f hf h2

omit [Fintype G] [DecidableEq G] in
/-- A finite subgroup `H` of an additive commutative group inherits the same
odd-sum cancellation. -/
theorem sum_subgroup_odd_eq_zero (H : AddSubgroup G) [Fintype H] (f : G → M)
    (hf : ∀ x : G, f (-x) = -f x) (h2 : ∀ x : G, x = -x → f x = 0) :
    ∑ x : H, f (x : G) = 0 := by
  classical
  let fH : H → M := fun x => f (x : G)
  have hfH : ∀ x : H, fH (-x) = -fH x := by
    intro x
    change f (-(x : G)) = -f (x : G)
    exact hf (x : G)
  have h2H : ∀ x : H, x = -x → fH x = 0 := by
    intro x hx
    apply h2 (x : G)
    exact congrArg Subtype.val hx
  exact sum_neg_eq_zero fH hfH h2H

end Abstract

end FiniteGroupOddSum
