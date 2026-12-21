import Mathlib

namespace T0001_R65_3

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod r` in an additive group `G`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul; rw [ZMod.val_add, nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

/-- **Split-NAF MITM collision recovery**:
if a left NAF scalar `n1` and right NAF scalar `n2` (shifted by `2^L1`) satisfy the
meet-in-the-middle table collision `[n1]P = Q - [n2]([2^L1]P)`, then
`[n1 + n2 * 2^L1]P = Q`. -/
theorem naf_mitm_collision_recovery (P Q : G) (hord : r • P = 0)
    (n1 n2 shift : ZMod r)
    (hcoll : ecMul n1 P = Q - ecMul n2 (ecMul shift P)) :
    ecMul (n1 + n2 * shift) P = Q := by
  rw [ecMul_add P hord, ecMul_mul P hord, hcoll, sub_add_cancel]

/-- **Converse completeness of split-NAF MITM**:
every target `Q = [n1 + n2 * shift]P` produces the table match `[n1]P = Q - [n2]([shift]P)`. -/
theorem naf_mitm_complete (P Q : G) (hord : r • P = 0)
    (n1 n2 shift : ZMod r)
    (hQ : Q = ecMul (n1 + n2 * shift) P) :
    ecMul n1 P = Q - ecMul n2 (ecMul shift P) := by
  rw [hQ, ecMul_add P hord, ecMul_mul P hord, add_sub_cancel_right]

end T0001_R65_3
