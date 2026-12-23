import Mathlib.Tactic

namespace ECDLP.R325

/-- Plain Pollard-Rho collision extraction in the prime-order scalar field. -/
theorem H1 (r : ℕ) [Fact (Nat.Prime r)] (k ai bi aj bj : ZMod r)
    (hcoll : ai + bi * k = aj + bj * k)
    (hden : bi - bj ≠ 0) :
    k = -(ai - aj) / (bi - bj) := by
  have hmul : (bi - bj) * k = -(ai - aj) := by
    linear_combination hcoll
  field_simp [hden]
  linear_combination hmul

/-- Negation-map collision extraction: both the plus and minus branches. -/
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

/-- `ECDLP.R325.H3`: the Shoup generic-group barrier inequality
`q (q - 1) < r` under `1 ≤ r`, `1 ≤ q`, and `q^2 ≤ r`. -/
theorem H3 (r q : ℕ) (_hr : 1 ≤ r) (hq : 1 ≤ q) (hq2 : q ^ 2 ≤ r) :
    q * (q - 1) < r := by
  have hqpos : 0 < q := by omega
  have hminus : q - 1 < q := by omega
  have hmul : q * (q - 1) < q * q := Nat.mul_lt_mul_of_pos_left hminus hqpos
  have hlt : q * (q - 1) < q ^ 2 := by
    simpa [pow_two] using hmul
  exact lt_of_lt_of_le hlt hq2

/-- `ECDLP.R325.main`: packaging direct collision extraction, negation-map
collision extraction, and the Shoup GGM barrier inequality. -/
theorem main (r q : ℕ) [Fact (Nat.Prime r)] (hr : 1 ≤ r) (hq : 1 ≤ q)
    (hq2 : q ^ 2 ≤ r) (k ai bi aj bj : ZMod r) :
    (bi - bj ≠ 0 → ai + bi * k = aj + bj * k →
      k = -(ai - aj) / (bi - bj)) ∧
    (bi + bj ≠ 0 → ai + bi * k = -(aj + bj * k) →
      k = -(ai + aj) / (bi + bj)) ∧
    q * (q - 1) < r := by
  exact ⟨(H2 r k ai bi aj bj).1, (H2 r k ai bi aj bj).2, H3 r q hr hq hq2⟩

end ECDLP.R325
