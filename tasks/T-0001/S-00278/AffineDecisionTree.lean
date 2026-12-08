import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Defs
import Mathlib.Tactic.Ring

namespace AffineTreeBarrier

/-- Coefficients of an affine form in one variable. -/
structure AffineForm (K : Type*) where
  slope : K
  intercept : K

namespace AffineForm

variable {K : Type*} [Field K]

def eval (f : AffineForm K) (x : K) : K := f.slope * x + f.intercept

/-- Agreement at two distinct inputs gives equality of the coefficients. -/
theorem eq_of_agree_at_two {f g : AffineForm K} {x y : K} (hxy : x ≠ y)
    (hx : f.eval x = g.eval x) (hy : f.eval y = g.eval y) : f = g := by
  change f.slope * x + f.intercept = g.slope * x + g.intercept at hx
  change f.slope * y + f.intercept = g.slope * y + g.intercept at hy
  have hprod : (f.slope - g.slope) * (x - y) = 0 := by
    calc
      (f.slope - g.slope) * (x - y) =
          ((f.slope * x + f.intercept) - (g.slope * x + g.intercept)) -
          ((f.slope * y + f.intercept) - (g.slope * y + g.intercept)) := by ring
      _ = 0 := by simp only [hx, hy, sub_self]
  have hs : f.slope = g.slope :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hxy))
  have hi : f.intercept = g.intercept := add_left_cancel (by simpa only [hs] using hx)
  cases f
  cases g
  simp_all

variable [Fintype K] [DecidableEq K]

def agreementInputs (f g : AffineForm K) : Finset K :=
  Finset.univ.filter fun x => f.eval x = g.eval x

theorem mem_agreementInputs {f g : AffineForm K} {x : K} :
    x ∈ agreementInputs f g ↔ f.eval x = g.eval x := by simp [agreementInputs]

/-- Distinct affine forms agree at at most one input. -/
theorem card_agreement_le_one {f g : AffineForm K} (hfg : f ≠ g) :
    (agreementInputs f g).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  exact hfg (eq_of_agree_at_two hxy (mem_agreementInputs.mp hx) (mem_agreementInputs.mp hy))

end AffineForm

/-- A deterministic finite tree with an affine-equality test at each internal node. -/
inductive DecisionTree (K : Type*) where
  | leaf (guess : K)
  | branch (f g : AffineForm K) (yes no : DecisionTree K)

namespace DecisionTree

variable {K : Type*}

def height : DecisionTree K → ℕ
  | .leaf _ => 0
  | .branch _ _ yes no => max yes.height no.height + 1

variable [Field K] [DecidableEq K]

def eval : DecisionTree K → K → K
  | .leaf guess, _ => guess
  | .branch f g yes no, x => if f.eval x = g.eval x then yes.eval x else no.eval x

variable [Fintype K]

def success (tree : DecisionTree K) : Finset K :=
  Finset.univ.filter fun x => tree.eval x = x

theorem mem_success {tree : DecisionTree K} {x : K} :
    x ∈ tree.success ↔ tree.eval x = x := by simp [success]

/-- At most one successful input per level, plus the leaf's single guess. -/
theorem success_card_le_height_add_one (tree : DecisionTree K) :
    tree.success.card ≤ tree.height + 1 := by
  induction tree with
  | leaf guess =>
      have hsubset : (leaf guess).success ⊆ {guess} := by
        intro x hx
        have h : guess = x := mem_success.mp hx
        exact Finset.mem_singleton.mpr h.symm
      simpa only [height, Nat.zero_add, Finset.card_singleton] using
        Finset.card_le_card hsubset
  | branch f g yes no ih_yes ih_no =>
      by_cases hfg : f = g
      · subst g
        have hsubset : (branch f f yes no).success ⊆ yes.success := by
          intro x hx
          apply mem_success.mpr
          simpa [eval] using mem_success.mp hx
        calc
          (branch f f yes no).success.card ≤ yes.success.card := Finset.card_le_card hsubset
          _ ≤ yes.height + 1 := ih_yes
          _ ≤ max yes.height no.height + 1 := Nat.add_le_add_right (le_max_left _ _) 1
          _ ≤ (branch f f yes no).height + 1 := Nat.le_succ _
      · have hsubset : (branch f g yes no).success ⊆
            f.agreementInputs g ∪ no.success := by
          intro x hx
          by_cases h : f.eval x = g.eval x
          · exact Finset.mem_union.mpr (Or.inl (AffineForm.mem_agreementInputs.mpr h))
          · apply Finset.mem_union.mpr
            apply Or.inr
            apply mem_success.mpr
            simpa only [eval, ite_eq_right h] using mem_success.mp hx
        calc
          (branch f g yes no).success.card ≤ (f.agreementInputs g ∪ no.success).card :=
            Finset.card_le_card hsubset
          _ ≤ (f.agreementInputs g).card + no.success.card := Finset.card_union_le _ _
          _ ≤ 1 + (no.height + 1) := Nat.add_le_add (AffineForm.card_agreement_le_one hfg) ih_no
          _ = no.height + 1 + 1 := Nat.add_comm _ _
          _ ≤ (branch f g yes no).height + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (le_max_right _ _) 1) 1

end DecisionTree
end AffineTreeBarrier

open scoped BigOperators

namespace AffineTreeBarrier.DecisionTree

variable {K Ω : Type*} [Field K] [DecidableEq K] [Fintype K] [Fintype Ω]

/-- Sum the successful-input counts over a finite set of independent coin outcomes. -/
theorem sum_success_card_le (trees : Ω → DecisionTree K) (h : ℕ)
    (hdepth : ∀ coins, (trees coins).height ≤ h) :
    (∑ coins : Ω, (trees coins).success.card) ≤ Fintype.card Ω * (h + 1) := by
  calc
    _ ≤ ∑ _coins : Ω, (h + 1) := by
      apply Finset.sum_le_sum
      intro coins _
      exact (success_card_le_height_add_one (trees coins)).trans
        (Nat.add_le_add_right (hdepth coins) 1)
    _ = _ := by simp

end AffineTreeBarrier.DecisionTree
