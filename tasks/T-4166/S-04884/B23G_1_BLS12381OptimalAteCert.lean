import Mathlib.Tactic.NormNum

namespace B23G_1

def u381 : ℤ := -0xd201000000010000
def r381 : ℤ := u381 ^ 4 - u381 ^ 2 + 1
def p381 : ℤ := ((u381 - 1) ^ 2 * r381) / 3 + u381

/-- Machine-checked concrete `BLS12-381` Optimal-Ate & Final-Exponentiation Certificate:
    exact `r ∣ (p - u)`, `r ∣ (p^2 - u^2)`, `r ∣ (p^4 - p^2 + 1)`, `r ∣ (p^6 + 1)`, and
    exact 381-bit Hayashida hard-part identity `3*(p^4 - p^2 + 1) = r * ((u - 1)^2*(p + u)*(p^2 + u^2 - 1) + 3)`. -/
theorem bls12_381_optimal_ate_and_hard_part_cert :
    (p381 - u381) % r381 = 0 ∧
    (p381 ^ 2 - u381 ^ 2) % r381 = 0 ∧
    (p381 ^ 4 - p381 ^ 2 + 1) % r381 = 0 ∧
    (p381 ^ 6 + 1) % r381 = 0 ∧
    3 * (p381 ^ 4 - p381 ^ 2 + 1) =
      r381 * ((u381 - 1) ^ 2 * (p381 + u381) * (p381 ^ 2 + u381 ^ 2 - 1) + 3) := by
  unfold p381 r381 u381
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B23G_1
