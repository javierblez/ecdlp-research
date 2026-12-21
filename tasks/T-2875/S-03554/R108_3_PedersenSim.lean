import Mathlib

namespace T0104_R108_3

/-- Multi-input Pedersen commitment balance in any `AddCommGroup`:
if `m_in1 + m_in2 = m_out1 + m_out2` and `r_in1 + r_in2 = r_out1 + r_out2`,
then the sum of input commitments equals the sum of output commitments. -/
theorem pedersen_multi_input_balance {G : Type*} [AddCommGroup G]
    (P H : G) (mi1 mi2 mo1 mo2 ri1 ri2 ro1 ro2 : ℤ)
    (hm : mi1 + mi2 = mo1 + mo2) (hr : ri1 + ri2 = ro1 + ro2) :
    (mi1 • P + ri1 • H) + (mi2 • P + ri2 • H) =
    (mo1 • P + ro1 • H) + (mo2 • P + ro2 • H) := by
  have hL : (mi1 • P + ri1 • H) + (mi2 • P + ri2 • H) = (mi1 + mi2) • P + (ri1 + ri2) • H := by
    rw [add_zsmul, add_zsmul]; abel
  have hR : (mo1 • P + ro1 • H) + (mo2 • P + ro2 • H) = (mo1 + mo2) • P + (ro1 + ro2) • H := by
    rw [add_zsmul, add_zsmul]; abel
  rw [hL, hR, hm, hr]

end T0104_R108_3
