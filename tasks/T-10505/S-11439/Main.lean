import Mathlib

namespace ECDLP.R1106

/-- Equivalence-class quotient conservation, part 1:
if an automorphism group of order `c ≥ 1` partitions the `r`-element
prime-order subgroup into `r_eff` classes (`c * r_eff ≥ r`) and the
quotient search uses `q_eff` queries with `q_eff^2 ≥ r_eff`, then the
original search space still satisfies `c * q_eff^2 ≥ r`. -/
theorem H2_part1 (c r r_eff q_eff : ℕ)
    (_hc : c ≥ 1) (hcr : c * r_eff ≥ r) (hq : q_eff ^ 2 ≥ r_eff) :
    c * q_eff ^ 2 ≥ r := by
  have hmul : c * r_eff ≤ c * q_eff ^ 2 := Nat.mul_le_mul_left c hq
  exact le_trans hcr hmul

/-- Equivalence-class quotient conservation, part 2:
for the universal negation map (`c = 2`), `2 * q_eff^2 ≥ r` implies
`(2 * q_eff)^2 ≥ 2 * r`, so the squared work bound carries the same
constant factor `2` (at most a `sqrt 2` speedup). -/
theorem H2_part2 (r q_eff : ℕ)
    (h : 2 * q_eff ^ 2 ≥ r) :
    (2 * q_eff) ^ 2 ≥ 2 * r := by
  have hid : (2 * q_eff) ^ 2 = 2 * (2 * q_eff ^ 2) := by ring
  rw [hid]
  exact Nat.mul_le_mul_left 2 h

/-- The exact two-part `Nat` conjunction for constant-order equivalence-class
quotient conservation (ECDLP.R1106.H2). -/
theorem H2 (c r r_eff q_eff : ℕ) :
    (c ≥ 1 → c * r_eff ≥ r → q_eff ^ 2 ≥ r_eff → c * q_eff ^ 2 ≥ r) ∧
    (2 * q_eff ^ 2 ≥ r → (2 * q_eff) ^ 2 ≥ 2 * r) := by
  refine ⟨?_, ?_⟩
  · intro hc hcr hq
    exact H2_part1 c r r_eff q_eff hc hcr hq
  · intro h
    exact H2_part2 r q_eff h

/-- Alias for compatibility with the parent reduction's naming style. -/
theorem main (c r r_eff q_eff : ℕ) :
    (c ≥ 1 → c * r_eff ≥ r → q_eff ^ 2 ≥ r_eff → c * q_eff ^ 2 ≥ r) ∧
    (2 * q_eff ^ 2 ≥ r → (2 * q_eff) ^ 2 ≥ 2 * r) :=
  H2 c r r_eff q_eff

end ECDLP.R1106

/-- Root-level compatibility alias for `ECDLP.R1106.H2`. -/
theorem ECDLP_R1106_H2 (c r r_eff q_eff : ℕ) :
    (c ≥ 1 → c * r_eff ≥ r → q_eff ^ 2 ≥ r_eff → c * q_eff ^ 2 ≥ r) ∧
    (2 * q_eff ^ 2 ≥ r → (2 * q_eff) ^ 2 ≥ 2 * r) :=
  ECDLP.R1106.H2 c r r_eff q_eff
