import Mathlib.Tactic

namespace ECDLP.R325

/-- Negation-map collision extraction in the prime-order scalar field `ZMod r`.
A canonicalized collision identifies `R_i` with either `R_j` or `-R_j`:
the plus branch gives `k = -(a_i - a_j)/(b_i - b_j)` and the minus branch
gives `k = -(a_i + a_j)/(b_i + b_j)`. -/
theorem H2 (r : ℕ) [Fact (Nat.Prime r)] (k ai bi aj bj : ZMod r) :
    (bi - bj ≠ 0 → ai + bi * k = aj + bj * k →
      k = -(ai - aj) / (bi - bj)) ∧
    (bi + bj ≠ 0 → ai + bi * k = -(aj + bj * k) →
      k = -(ai + aj) / (bi + bj)) := by
  constructor
  · intro hden hcoll
    have hmul : (bi - bj) * k = -(ai - aj) := by
      linear_combination hcoll
    field_simp [hden]
    linear_combination hmul
  · intro hden hcoll
    have hmul : (bi + bj) * k = -(ai + aj) := by
      linear_combination hcoll
    field_simp [hden]
    linear_combination hmul

end ECDLP.R325
