import Mathlib

namespace R100_2_wNAFWeight

/-- 3-NAF spacing predicate: after every nonzero digit, the next two digits are zero. -/
def is3NAF : List ℤ → Prop
  | [] => True
  | [_] => True
  | [a, b] => a = 0 ∨ b = 0
  | a :: b :: c :: rest => (a = 0 ∨ (b = 0 ∧ c = 0)) ∧ is3NAF (b :: c :: rest)

def nzCount : List ℤ → ℕ
  | [] => 0
  | a :: rest => (if a = 0 then 0 else 1) + nzCount rest

/-- Exact `3-NAF` Hamming-weight upper bound: every `3-NAF` list `ds` satisfies
`3 * nzCount ds ≤ ds.length + 2`. -/
theorem wnaf3_weight_le_third : ∀ ds : List ℤ, is3NAF ds → 3 * nzCount ds ≤ ds.length + 2
  | [], _ => by simp [nzCount]
  | [_], _ => by simp only [nzCount, List.length_singleton]; split_ifs <;> omega
  | [a, b], hab => by
    simp only [nzCount, List.length_cons, List.length_nil]
    rcases hab with rfl | rfl <;> (simp only [↓reduceIte, zero_add, add_zero]; split_ifs <;> omega)
  | a :: b :: c :: rest, ⟨habc, hrest⟩ => by
    have h1 := wnaf3_weight_le_third (b :: c :: rest) hrest
    have h3 : 3 * nzCount rest ≤ rest.length + 2 := by
      cases rest with
      | nil => simp [nzCount]
      | cons d ds =>
        cases ds with
        | nil => simp only [nzCount, List.length_singleton]; split_ifs <;> omega
        | cons e es =>
          have hbc : is3NAF (c :: d :: e :: es) := hrest.2
          exact wnaf3_weight_le_third (d :: e :: es) hbc.2
    simp only [nzCount, List.length_cons] at h1 h3 ⊢
    rcases habc with rfl | ⟨rfl, rfl⟩
    · simp only [↓reduceIte, zero_add]; omega
    · simp only [↓reduceIte, zero_add] at h1 ⊢; split_ifs <;> omega

end R100_2_wNAFWeight
