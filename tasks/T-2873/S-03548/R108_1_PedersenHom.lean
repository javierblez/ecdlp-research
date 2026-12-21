import Mathlib

namespace T0104_R108_1

/-- Pedersen commitment additive homomorphism in any `AddCommGroup`:
`Commit(m1, r1) + Commit(m2, r2) = Commit(m1 + m2, r1 + r2)`. -/
theorem pedersen_homomorphic_add {G : Type*} [AddCommGroup G] (P H : G) (m1 m2 r1 r2 : ℤ) :
    (m1 • P + r1 • H) + (m2 • P + r2 • H) = (m1 + m2) • P + (r1 + r2) • H := by
  rw [add_zsmul, add_zsmul]
  abel

/-- Zero-sum confidential transaction balance proof:
if `m_in = m_out1 + m_out2` and `r_in = r_out1 + r_out2`, then
`Commit(m_in, r_in) = Commit(m_out1, r_out1) + Commit(m_out2, r_out2)`. -/
theorem pedersen_confidential_balance {G : Type*} [AddCommGroup G]
    (P H : G) (m_in m1 m2 r_in r1 r2 : ℤ)
    (hm : m_in = m1 + m2) (hr : r_in = r1 + r2) :
    m_in • P + r_in • H = (m1 • P + r1 • H) + (m2 • P + r2 • H) := by
  rw [hm, hr, ← pedersen_homomorphic_add]

end T0104_R108_1
