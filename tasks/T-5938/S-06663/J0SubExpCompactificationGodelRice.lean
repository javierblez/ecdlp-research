import Mathlib.Tactic

/-!
# System F, Godel Pairing, Rice Theorem Core, Kan Extension, and Compactification

Five logic, computability, category-theory, and topology theorems:
1. System F polymorphic Church numerals addition and multiplication laws.
2. Godel/Cantor pairing function exact injectivity on Nat x Nat.
3. Rice theorem diagonal fixed-point impossibility for nontrivial predicates.
4. Order-theoretic Kan extension uniqueness via antisymmetry.
5. One-point compactification disjointness: finite points never equal infinity.
-/

namespace J0SubExpCompactificationGodelRice

/-- System F Church numeral iteration satisfies addition and multiplication laws. -/
def chNum (n : ℕ) {α : Type*} (f : α → α) (x : α) : α := f^[n] x

theorem system_f_church_arith {α : Type*} (m n : ℕ) (f : α → α) (x : α) :
    chNum (m + n) f x = chNum m f (chNum n f x) ∧
    chNum (m * n) f x = chNum m (chNum n f) x := by
  constructor
  · simp [chNum, Function.iterate_add_apply]
  · simp only [chNum]
    rw [mul_comm m n]
    exact congrFun (Function.iterate_mul f n m) x

/-- Godel-Cantor pairing on Nat x Nat is strictly injective. -/
def godelPair (a b : ℕ) : ℕ := (a + b) * (a + b + 1) / 2 + b

theorem godel_pair_injective (a1 b1 a2 b2 : ℕ)
    (h : godelPair a1 b1 = godelPair a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have hsum : a1 + b1 = a2 + b2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs : a1 + b1 + 1 ≤ a2 + b2 := hlt
      have h1 : (a1 + b1 + 1) * (a1 + b1 + 2) ≤ (a2 + b2) * (a2 + b2 + 1) :=
        Nat.mul_le_mul hs (by omega)
      have h2 : (a1 + b1) * (a1 + b1 + 1) + 2 * (a1 + b1 + 1) =
          (a1 + b1 + 1) * (a1 + b1 + 2) := by ring
      simp only [godelPair] at h
      omega
    · have hs : a2 + b2 + 1 ≤ a1 + b1 := hgt
      have h1 : (a2 + b2 + 1) * (a2 + b2 + 2) ≤ (a1 + b1) * (a1 + b1 + 1) :=
        Nat.mul_le_mul hs (by omega)
      have h2 : (a2 + b2) * (a2 + b2 + 1) + 2 * (a2 + b2 + 1) =
          (a2 + b2 + 1) * (a2 + b2 + 2) := by ring
      simp only [godelPair] at h
      omega
  simp only [godelPair, hsum] at h
  omega

/-- Rice theorem diagonal core from the recursion-theorem fixed-point property. -/
theorem rice_theorem_diagonal {Code Sem : Type*}
    (eval : Code → Sem) (P : Sem → Prop) [DecidablePred P]
    (rec_thm : ∀ f : Code → Code, ∃ e : Code, eval (f e) = eval e) :
    ¬ ∃ (c1 c2 : Code), P (eval c1) ∧ ¬ P (eval c2) := by
  rintro ⟨c1, c2, hp1, hnp2⟩
  obtain ⟨e, he⟩ := rec_thm (fun e => if P (eval e) then c2 else c1)
  by_cases hpe : P (eval e)
  · simp [hpe] at he; exact hnp2 (he ▸ hpe)
  · simp [hpe] at he; exact hpe (he ▸ hp1)

/-- Order-theoretic left Kan extension uniqueness by universal property. -/
theorem kan_extension_unique {β : Type*} [PartialOrder β]
    (L1 L2 : β) (u : β → Prop)
    (h1 : ∀ x, L1 ≤ x ↔ u x) (h2 : ∀ x, L2 ≤ x ↔ u x) : L1 = L2 :=
  le_antisymm ((h1 L2).mpr ((h2 L2).mp le_rfl)) ((h2 L1).mpr ((h1 L1).mp le_rfl))

/-- One-point compactification embedding Option.some is injective and avoids Option.none. -/
theorem compactification_embed_props {α : Type*} (x y : α) :
    (Option.some x = Option.some y ↔ x = y) ∧ (Option.some x ≠ (Option.none : Option α)) :=
  ⟨by simp, Option.some_ne_none x⟩

end J0SubExpCompactificationGodelRice
