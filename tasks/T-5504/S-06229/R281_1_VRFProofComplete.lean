import Mathlib.Tactic

namespace ECDLP.R281

/-- Completeness of EC-VRF DLEQ proof: `s • P + c • Y = U` and `s • H + c • Gam = V`. -/
theorem vrf_dleq_complete {G : Type*} [AddCommGroup G]
    (P H Y Gam U V : G) (x k c s : ℤ)
    (hY : Y = x • P) (hG : Gam = x • H)
    (hU : U = k • P) (hV : V = k • H)
    (hs : s = k - c * x) :
    s • P + c • Y = U ∧ s • H + c • Gam = V := by
  subst hY hG hU hV hs
  constructor
  · rw [← mul_zsmul, ← add_zsmul]; ring_nf
  · rw [← mul_zsmul, ← add_zsmul]; ring_nf

end ECDLP.R281
