import Mathlib.Tactic

namespace BLSPKAgg

theorem bls_pk_agg {G2 : Type*} [AddCommGroup G2] (x1 x2 : ℤ) (P0 : G2) :
    x1 • P0 + x2 • P0 = (x1 + x2) • P0 := by
  rw [add_zsmul]

end BLSPKAgg
