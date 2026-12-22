import Mathlib.Tactic

namespace KZGRandBatch

theorem kzg_rand_batch_2 {G : Type*} [AddCommGroup G]
    (t y1 y2 : ℤ) (G0 C1 C2 W1 W2 : G)
    (h1 : C1 - y1 • G0 = W1) (h2 : C2 - y2 • G0 = W2) :
    (C1 + t • C2) - (y1 + t * y2) • G0 = W1 + t • W2 := by
  rw [← h1, ← h2, zsmul_sub, add_zsmul, mul_zsmul]
  abel

end KZGRandBatch
