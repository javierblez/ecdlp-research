import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace FiniteMaskTreeCoverage

/-- A fixed finite tree with one child per feedback symbol at every query. -/
inductive Tree (α : Type*) (b : ℕ) where
  | stop : Tree α b
  | ask (mask : Finset α) (miss : ∀ a : α, a ∉ mask → Fin b)
      (child : Fin b → Tree α b) : Tree α b

variable {α : Type*} {b : ℕ}

/-- Evaluate a fixed label. A mask hit succeeds immediately and a terminal fails. -/
def evaluate [DecidableEq α] : Tree α b → α → Bool
  | .stop, _ => false
  | .ask mask miss child, a =>
      if h : a ∈ mask then true else evaluate (child (miss a h)) a

/-- Successful labels from a given finite population. -/
def success [DecidableEq α] (labels : Finset α) (tree : Tree α b) : Finset α :=
  labels.filter fun a => evaluate tree a = true

def depthAtMost : ℕ → Tree α b → Prop
  | _, .stop => True
  | 0, .ask _ _ _ => False
  | h + 1, .ask _ _ child => ∀ i, depthAtMost h (child i)

def masksBounded (c : ℕ) : Tree α b → Prop
  | .stop => True
  | .ask mask _ child => mask.card ≤ c ∧ ∀ i, masksBounded c (child i)

def capacity (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => c + b * capacity b c h

/-- The successful population is bounded by the fixed branching recurrence. -/
theorem success_card_le [DecidableEq α] (labels : Finset α) (c h : ℕ) (tree : Tree α b)
    (hdepth : depthAtMost h tree) (hmasks : masksBounded c tree) :
    (success labels tree).card ≤ capacity b c h := by
  induction h generalizing tree with
  | zero =>
    cases tree with
    | stop => simp [success, evaluate, capacity]
    | ask _ _ _ => exact False.elim hdepth
  | succ h ih =>
    cases tree with
    | stop => simp [success, evaluate]
    | ask mask miss child =>
      change ∀ i, depthAtMost h (child i) at hdepth
      change mask.card ≤ c ∧ ∀ i, masksBounded c (child i) at hmasks
      let children := (Finset.univ : Finset (Fin b)).biUnion fun i => success labels (child i)
      have hsubset : success labels (.ask mask miss child) ⊆ mask ∪ children := by
        intro a ha
        obtain ⟨hlabel, heval⟩ := Finset.mem_filter.mp ha
        by_cases hhit : a ∈ mask
        · exact Finset.mem_union.mpr (Or.inl hhit)
        · have hchild : evaluate (child (miss a hhit)) a = true := by
            simpa only [evaluate, dite_eq_right hhit] using heval
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
            ⟨miss a hhit, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hlabel, hchild⟩⟩))
      have hunion : children.card ≤ b * capacity b c h := by
        simpa [children] using
          (Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin b))
            (fun i => success labels (child i)) (capacity b c h)
            (fun i _ => ih (child i) (hdepth i) (hmasks.2 i)))
      calc
        (success labels (.ask mask miss child)).card ≤ (mask ∪ children).card :=
          Finset.card_le_card hsubset
        _ ≤ mask.card + children.card := Finset.card_union_le _ _
        _ ≤ c + b * capacity b c h := Nat.add_le_add hmasks.1 hunion
        _ = capacity b c (h + 1) := rfl

theorem capacity_single_symbol (c h : ℕ) : capacity 1 c h = h * c := by
  induction h with
  | zero => simp [capacity]
  | succ h ih => simp [capacity, ih, Nat.succ_mul, Nat.add_comm]

theorem success_card_single_symbol [DecidableEq α] (labels : Finset α) (c h : ℕ)
    (tree : Tree α 1) (hdepth : depthAtMost h tree) (hmasks : masksBounded c tree) :
    (success labels tree).card ≤ h * c := by
  simpa only [capacity_single_symbol] using success_card_le labels c h tree hdepth hmasks

theorem success_card_depth_one [DecidableEq α] (labels : Finset α) (c : ℕ)
    (tree : Tree α b) (hdepth : depthAtMost 1 tree) (hmasks : masksBounded c tree) :
    (success labels tree).card ≤ c := by
  simpa [capacity] using success_card_le labels c 1 tree hdepth hmasks

/-- Every mask of the fixed tree belongs to the given finite menu. -/
def usesMenu (menu : Finset (Finset α)) : Tree α b → Prop
  | .stop => True
  | .ask mask _ child => mask ∈ menu ∧ ∀ i, usesMenu menu (child i)

/-- Only labels in the union of the menu can succeed, at any tree depth. -/
theorem success_subset_menu [DecidableEq α] (labels : Finset α) (menu : Finset (Finset α))
    (tree : Tree α b) (hmenu : usesMenu menu tree) : success labels tree ⊆ menu.biUnion id := by
  induction tree with
  | stop => simp [success, evaluate]
  | ask mask miss child ih =>
    change mask ∈ menu ∧ ∀ i, usesMenu menu (child i) at hmenu
    intro a ha
    obtain ⟨hlabel, heval⟩ := Finset.mem_filter.mp ha
    by_cases hhit : a ∈ mask
    · exact Finset.mem_biUnion.mpr ⟨mask, hmenu.1, hhit⟩
    · have hchild : evaluate (child (miss a hhit)) a = true := by
        simpa only [evaluate, dite_eq_right hhit] using heval
      exact ih (miss a hhit) (hmenu.2 (miss a hhit)) (Finset.mem_filter.mpr ⟨hlabel, hchild⟩)

theorem success_card_le_menu [DecidableEq α] (labels : Finset α) (menu : Finset (Finset α))
    (tree : Tree α b) (hmenu : usesMenu menu tree) :
    (success labels tree).card ≤ (menu.biUnion id).card :=
  Finset.card_le_card (success_subset_menu labels menu tree hmenu)

end FiniteMaskTreeCoverage
