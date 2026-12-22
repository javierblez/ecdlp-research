import Mathlib.Tactic

namespace ChaumPedersenRandBatch

theorem chaum_pedersen_rand_batch {G : Type*} [AddCommGroup G]
    (x k c t : ℤ) (G0 H0 : G) :
    (k - c * x) • (G0 + t • H0) + c • (x • G0 + t • (x • H0)) =
    k • G0 + t • (k • H0) := by
  have h1 : (k - c * x) • G0 + c • (x • G0) = k • G0 := by
    rw [← mul_zsmul, ← add_zsmul]; congr 1; ring
  have h2 : (k - c * x) • (t • H0) + c • (t • (x • H0)) = t • (k • H0) := by
    rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul]
    congr 1; ring
  rw [zsmul_add, zsmul_add]
  calc
    (k - c * x) • G0 + (k - c * x) • (t • H0) + (c • (x • G0) + c • (t • (x • H0)))
        = ((k - c * x) • G0 + c • (x • G0)) + ((k - c * x) • (t • H0) + c • (t • (x • H0))) := by abel
    _ = k • G0 + t • (k • H0) := by rw [h1, h2]

end ChaumPedersenRandBatch
