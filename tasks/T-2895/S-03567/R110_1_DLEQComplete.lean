import Mathlib

namespace T0104_R110_1

/-- Chaum-Pedersen DLEQ completeness in any `AddCommGroup`:
an honest prover with witness `x` (`X = x • P`, `Y = x • H`) and nonce `k` (`A = k • P`, `B = k • H`)
produces `s = k + e * x` satisfying both verification equations simultaneously. -/
theorem dleq_completeness {G : Type*} [AddCommGroup G] (P H X Y A B : G) (x k e s : ℤ)
    (hX : X = x • P) (hY : Y = x • H) (hA : A = k • P) (hB : B = k • H) (hs : s = k + e * x) :
    s • P = A + e • X ∧ s • H = B + e • Y := by
  constructor
  · rw [hs, hA, hX, add_zsmul, mul_zsmul]
  · rw [hs, hB, hY, add_zsmul, mul_zsmul]

end T0104_R110_1
