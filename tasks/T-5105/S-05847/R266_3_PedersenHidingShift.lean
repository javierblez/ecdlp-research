import Mathlib.Tactic

namespace ECDLP.R266

/-- Pedersen commitment trapdoor equivocation (perfect hiding):
    if `H = s • P`, then `(m - s * q) • P + (r + q) • H = m • P + r • H`. -/
theorem pedersen_hiding_shift {G : Type*} [AddCommGroup G]
    (P H : G) (s m r q : ℤ)
    (htrap : H = s • P) :
    (m - s * q) • P + (r + q) • H = m • P + r • H := by
  rw [htrap, sub_zsmul, add_zsmul, mul_comm s q, mul_zsmul]
  abel

end ECDLP.R266
