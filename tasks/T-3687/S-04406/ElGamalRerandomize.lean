import Mathlib

theorem elgamal_ec_rerandomize {G : Type*} [AddCommGroup G]
    (G0 Y M : G) (k r : ℤ) :
    (k • G0 + r • G0, (M + k • Y) + r • Y) =
      ((k + r) • G0, M + (k + r) • Y) := by
  apply Prod.ext
  · simp only [add_zsmul]
  · simp only [add_zsmul, add_assoc]
