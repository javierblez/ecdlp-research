import Mathlib.Tactic

namespace JouxGroupComm

theorem joux_three_party_comm {G : Type*} [AddCommGroup G]
    (a b c : ℤ) (G0 : G) :
    c • (b • (a • G0)) = a • (c • (b • G0)) := by
  rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  congr 1
  ring

end JouxGroupComm
