import Mathlib.Tactic

namespace BLSSigAgg

theorem bls_sig_agg {G1 : Type*} [AddCommGroup G1] (x1 x2 : ℤ) (H0 : G1) :
    x1 • H0 + x2 • H0 = (x1 + x2) • H0 := by
  rw [add_zsmul]

end BLSSigAgg
