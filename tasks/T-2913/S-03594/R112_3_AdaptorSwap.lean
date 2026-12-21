import Mathlib

namespace T0104_R112_3

/-- Cross-chain Adaptor Signature witness consistency in two `AddCommGroup`s `G1, G2`:
if the same secret scalar `t` adapts `sA = shA + t` on chain A (`T_A = t • P_A`) and
`sB = shB + t` on chain B (`T_B = t • P_B`), then extracting `t = sA - shA` from chain A
completes chain B's signature `sB • P_B = (R_B + T_B) + eB • Q_B`. -/
theorem cross_chain_adaptor_swap {G : Type*} [AddCommGroup G]
    (P_B Q_B R_B T_B : G) (sA shA shB t eB : ℤ)
    (hA : sA = shA + t) (hT : T_B = t • P_B)
    (hpreB : shB • P_B + T_B = (R_B + T_B) + eB • Q_B) :
    (shB + (sA - shA)) • P_B = (R_B + T_B) + eB • Q_B := by
  have ht : sA - shA = t := by linarith
  rw [ht, add_zsmul, ← hT]
  exact hpreB

end T0104_R112_3
