import Mathlib

/-!
# ECDLP.R1108.H2: Arithmetic-to-Bit-Complexity Overhead Conservation

For a general prime-field elliptic curve
`E / F_p : y^2 = x^3 + a x + b` with prime-order subgroup of order `r`, let

* `b >= 1` be the field bit-length;
* `M_b >= b` be the bit cost of one field multiplication;
* `c_grp` be the number of field multiplications per group operation;
* `Q` be the number of group operations, with group-operation floor `Q^2 >= r`;
* `B` be the total bit complexity, with `B >= Q * c_grp * M_b`.

The theorem proves the two conservation consequences required by R1108:

1. `B^2 >= (c_grp * M_b)^2 * r`;
2. `B >= Q * c_grp * b`.

Both are purely arithmetic consequences of the floor assumptions, so
coordinate-system choices or fast field multiplication can only change the
factor `c_grp * M_b`, not the `sqrt(r)` dependence.
-/

namespace ECDLP.R1108

/-- Squaring is monotone on natural numbers. -/
private lemma sq_le_sq {a b : ℕ} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  Nat.pow_le_pow_left h 2

/-- Bit-complexity square conservation: from `Q^2 >= r` and
`B >= Q * c_grp * M_b`, conclude
`B^2 >= (c_grp * M_b)^2 * r`. -/
theorem H2_bit_square (r Q M_b c_grp B : ℕ)
    (hQ : r ≤ Q ^ 2) (hB : Q * c_grp * M_b ≤ B) :
    (c_grp * M_b) ^ 2 * r ≤ B ^ 2 := by
  have hB2 : (Q * c_grp * M_b) ^ 2 ≤ B ^ 2 := sq_le_sq hB
  have hQ2 : (c_grp * M_b) ^ 2 * r ≤ (c_grp * M_b) ^ 2 * Q ^ 2 :=
    Nat.mul_le_mul_left ((c_grp * M_b) ^ 2) hQ
  have heq : (Q * c_grp * M_b) ^ 2 = (c_grp * M_b) ^ 2 * Q ^ 2 := by
    ring
  calc
    (c_grp * M_b) ^ 2 * r ≤ (c_grp * M_b) ^ 2 * Q ^ 2 := hQ2
    _ = (Q * c_grp * M_b) ^ 2 := by rw [heq]
    _ ≤ B ^ 2 := hB2

/-- Bit-complexity linear conservation: from `b <= M_b` and
`B >= Q * c_grp * M_b`, conclude `B >= Q * c_grp * b`. -/
theorem H2_bit_linear (b Q c_grp M_b B : ℕ)
    (hMb : b ≤ M_b) (hB : Q * c_grp * M_b ≤ B) :
    Q * c_grp * b ≤ B := by
  have hmul : Q * c_grp * b ≤ Q * c_grp * M_b :=
    Nat.mul_le_mul_left (Q * c_grp) hMb
  exact le_trans hmul hB

/-- Target theorem `ECDLP.R1108.H2`: under the field bit-length and
multiplication-cost assumptions, the group-operation floor `Q^2 >= r`
implies both bit-complexity lower bounds. -/
theorem H2 (r b Q M_b c_grp B : ℕ)
    (_hb : 1 ≤ b) (hMb : b ≤ M_b) (hQ : r ≤ Q ^ 2)
    (hB : Q * c_grp * M_b ≤ B) :
    (c_grp * M_b) ^ 2 * r ≤ B ^ 2 ∧ Q * c_grp * b ≤ B := by
  constructor
  · exact H2_bit_square r Q M_b c_grp B hQ hB
  · exact H2_bit_linear b Q c_grp M_b B hMb hB

end ECDLP.R1108
