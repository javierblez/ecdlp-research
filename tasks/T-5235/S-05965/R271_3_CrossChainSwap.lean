import Mathlib.Tactic

namespace ECDLP.R271

/-- Atomic cross-chain adaptor-signature swap completion:
    publishing `sA = sA_hat + t` on chain A enables completing chain B's signature `sB_hat + (sA - sA_hat)`. -/
theorem adaptor_cross_chain_swap {G : Type*} [AddCommGroup G]
    (P QB RB T : G) (sA sA_hat sB_hat t eB : ℤ)
    (hT : T = t • P)
    (hsA : sA = sA_hat + t)
    (hsB : sB_hat • P = RB + eB • QB) :
    (sB_hat + (sA - sA_hat)) • P = (RB + T) + eB • QB := by
  have ht : sA - sA_hat = t := by omega
  rw [ht, add_zsmul, hsB, ← hT]
  abel

end ECDLP.R271
