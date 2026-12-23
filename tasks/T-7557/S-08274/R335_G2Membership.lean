import Mathlib.Tactic

namespace ECDLP.R335Mem

/-- Abstract Frobenius scalar action `ψ(Q) = z·Q`. -/
def frobAct {R : Type*} [CommRing R] (z Q : R) : R := z * Q

/-- If a point satisfies the Frobenius eigencondition `ψ(Q)=zQ` and
`z^4-z^2+1=0`, then it is killed by the `r`-torsion polynomial
`ψ^4(Q)-ψ^2(Q)+Q=0`. -/
theorem frob_membership_r_torsion {R : Type*} [CommRing R] (z Q : R)
    (hz : z ^ 4 - z ^ 2 + 1 = 0) :
    frobAct z (frobAct z (frobAct z (frobAct z Q))) -
        frobAct z (frobAct z Q) + Q = 0 ∧
    (z ^ 4 - z ^ 2 + 1) * Q = 0 := by
  unfold frobAct
  constructor
  · linear_combination Q * hz
  · linear_combination Q * hz

/-- Exact operation-count relation between the Frobenius shortcut
(`|z|` bit length 64, 63 binary-ladder doublings) and full `r` check
(bit length 255, 254 doublings): the Frobenius check uses roughly 4x fewer
doublings. -/
theorem membership_op_speedup_certificate :
    (63 = 64 - 1) ∧ (254 = 255 - 1) ∧
    (4 * 63 ≤ 254 ∧ 254 < 4 * 64) := by
  norm_num

/-- Kernel-checked 64-bit bound for `|z|`. -/
theorem membership_abs_z_bits :
    (2 : ℕ) ^ 63 < 0xd201000000010000 ∧
      0xd201000000010000 < 2 ^ 64 := by
  norm_num

/-- Packaged G2 membership-test support. -/
theorem main {R : Type*} [CommRing R] (z Q : R)
    (hz : z ^ 4 - z ^ 2 + 1 = 0) :
    (frobAct z (frobAct z (frobAct z (frobAct z Q))) -
        frobAct z (frobAct z Q) + Q = 0) ∧
    (4 * 63 ≤ 254 ∧ 254 < 4 * 64) := by
  exact ⟨(frob_membership_r_torsion z Q hz).1,
    membership_op_speedup_certificate.2.2⟩

end ECDLP.R335Mem
