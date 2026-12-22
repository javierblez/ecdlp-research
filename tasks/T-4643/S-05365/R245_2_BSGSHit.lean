import Mathlib.Tactic

namespace BSGSTableHit

theorem bsgs_table_hit_recover {G : Type*} [AddCommGroup G]
    (i m j : ℤ) (G0 Q : G)
    (h : Q - i • (m • G0) = j • G0) :
    Q = (i * m + j) • G0 := by
  have h1 : Q = i • (m • G0) + j • G0 := eq_add_of_sub_eq' h
  rw [h1, ← mul_zsmul, ← add_zsmul]

end BSGSTableHit
