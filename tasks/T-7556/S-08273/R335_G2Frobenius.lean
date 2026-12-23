import Mathlib.Tactic

namespace ECDLP.R335Frob

/-- Abstract Frobenius scalar action `ψ(Q) = z·Q`. -/
def frobAct {R : Type*} [CommRing R] (z Q : R) : R := z * Q

/-- 4D GLS relation: if `z^4 - z^2 + 1 = 0`, then
`ψ^4(Q) - ψ^2(Q) + Q = 0` and `ψ^2(Q) = z^2·Q`. -/
theorem g2_gls4_relation {R : Type*} [CommRing R] (z Q : R)
    (hz : z ^ 4 - z ^ 2 + 1 = 0) :
    frobAct z (frobAct z (frobAct z (frobAct z Q))) -
        frobAct z (frobAct z Q) + Q = 0 ∧
    frobAct z (frobAct z Q) = z ^ 2 * Q := by
  unfold frobAct
  constructor
  · linear_combination Q * hz
  · ring

/-- Sixth Frobenius power: `ψ^6(Q) = -Q` whenever `z^4 - z^2 + 1 = 0`. -/
theorem g2_psi6_neg {R : Type*} [CommRing R] (z Q : R)
    (hz : z ^ 4 - z ^ 2 + 1 = 0) :
    frobAct z (frobAct z (frobAct z (frobAct z (frobAct z (frobAct z Q))))) = -Q := by
  unfold frobAct
  have h6 : z ^ 6 = -1 := by
    linear_combination (z ^ 2 + 1) * hz
  calc
    z * (z * (z * (z * (z * (z * Q))))) = z ^ 6 * Q := by ring
    _ = -Q := by rw [h6]; ring

/-- Signed base-`B` expansion identity: if an integer `k` has base-`B`
digits `d0 + d1*B + d2*B^2 + d3*B^3`, then with `z = -B` it equals
`d0 + (-d1)*z + d2*z^2 + (-d3)*z^3`, giving 4D GLS coefficients
`(d0, -d1, d2, -d3)`. -/
theorem gls4_signed_base_identity (B d0 d1 d2 d3 : ℤ) :
    d0 + d1 * B + d2 * B ^ 2 + d3 * B ^ 3 =
      d0 + (-d1) * (-B) + d2 * (-B) ^ 2 + (-d3) * (-B) ^ 3 := by
  ring

/-- Kernel-checked 64-bit bound for the BLS12-381 seed `|z|`. -/
theorem bls12_abs_z_lt_two_pow_64 :
    (2 : ℕ) ^ 63 < 0xd201000000010000 ∧
      0xd201000000010000 < 2 ^ 64 := by
  norm_num

/-- Packaged G2 Frobenius/GLS support. -/
theorem main {R : Type*} [CommRing R] (z Q : R)
    (hz : z ^ 4 - z ^ 2 + 1 = 0) :
    (frobAct z (frobAct z (frobAct z (frobAct z Q))) -
        frobAct z (frobAct z Q) + Q = 0) ∧
    ((2 : ℕ) ^ 63 < 0xd201000000010000 ∧
      0xd201000000010000 < 2 ^ 64) := by
  exact ⟨(g2_gls4_relation z Q hz).1, bls12_abs_z_lt_two_pow_64⟩

end ECDLP.R335Frob
