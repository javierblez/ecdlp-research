import Mathlib.Tactic

namespace ECDLP.R255

/-- Pippenger base-B windowed scalar decomposition in any additive abelian group G:
    if `k = k_lo + B * k_hi`, then `k • P = k_lo • P + B • (k_hi • P)`. -/
theorem pippenger_window_decomp {G : Type*} [AddCommGroup G]
    (P : G) (k k_lo k_hi B : ℤ)
    (hk : k = k_lo + B * k_hi) :
    k • P = k_lo • P + B • (k_hi • P) := by
  rw [hk, add_zsmul, mul_zsmul]

end ECDLP.R255
