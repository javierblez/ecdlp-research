import Mathlib.Tactic

namespace ChaumPedersenComplete

theorem chaum_pedersen_complete {G : Type*} [AddCommGroup G] (x k c : ℤ) (G0 H0 : G) :
    (k - c * x) • G0 + c • (x • G0) = k • G0 ∧
    (k - c * x) • H0 + c • (x • H0) = k • H0 := by
  constructor
  · rw [← mul_zsmul, ← add_zsmul]; congr 1; ring
  · rw [← mul_zsmul, ← add_zsmul]; congr 1; ring

end ChaumPedersenComplete
