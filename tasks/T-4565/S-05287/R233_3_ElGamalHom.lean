import Mathlib.Tactic

namespace ElGamalHomAdd

theorem elgamal_hom_add {G : Type*} [AddCommGroup G]
    (r1 r2 : ℤ) (M1 M2 PK : G) :
    (M1 + r1 • PK) + (M2 + r2 • PK) = (M1 + M2) + (r1 + r2) • PK := by
  rw [add_zsmul]
  abel

end ElGamalHomAdd
