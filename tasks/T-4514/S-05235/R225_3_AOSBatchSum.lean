import Mathlib.Tactic

namespace RingSigAOSBatchSum

theorem aos_batch_sum {G : Type*} [AddCommGroup G]
    (s1 s2 c1 c2 : ℤ) (G0 P1 P2 : G) :
    (s1 • G0 + c1 • P1) + (s2 • G0 + c2 • P2) =
    (s1 + s2) • G0 + (c1 • P1 + c2 • P2) := by
  rw [add_zsmul]
  abel

end RingSigAOSBatchSum
