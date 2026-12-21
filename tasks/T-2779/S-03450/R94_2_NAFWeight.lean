import Mathlib

namespace R94_2_NAFWeight

/-- Non-adjacent form (NAF) predicate: no two consecutive signed digits are both nonzero. -/
def isNAF : List ℤ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (a = 0 ∨ b = 0) ∧ isNAF (b :: rest)

/-- Hamming weight (count of nonzero digits) of a signed-digit representation. -/
def nzCount : List ℤ → ℕ
  | [] => 0
  | a :: rest => (if a = 0 then 0 else 1) + nzCount rest

/-- Exact NAF Hamming-weight upper bound: every NAF list `ds` satisfies
`2 * nzCount ds ≤ ds.length + 1`. -/
theorem naf_weight_le_half : ∀ ds : List ℤ, isNAF ds → 2 * nzCount ds ≤ ds.length + 1
  | [], _ => by simp [nzCount]
  | [_], _ => by simp only [nzCount, List.length_singleton]; split_ifs <;> omega
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    have h1 := naf_weight_le_half (b :: rest) hrest
    have h2 : 2 * nzCount rest ≤ rest.length + 1 := by
      cases rest with
      | nil => simp [nzCount]
      | cons c cs => exact naf_weight_le_half (c :: cs) hrest.2
    simp only [nzCount, List.length_cons] at h1 h2 ⊢
    rcases hab with rfl | rfl
    · simp only [↓reduceIte, zero_add]
      split_ifs at h1 ⊢ <;> omega
    · simp only [↓reduceIte, zero_add] at h1 ⊢
      split_ifs <;> omega

end R94_2_NAFWeight
