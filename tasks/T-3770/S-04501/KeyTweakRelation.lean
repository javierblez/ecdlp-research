import Mathlib

theorem key_tweak_relation {G : Type*} [AddCommGroup G]
    (G0 Y Y' : G) (sk tw : ℤ)
    (hY' : Y' = Y + tw • G0) (hY : Y = sk • G0) :
    Y' = (sk + tw) • G0 := by
  rw [hY', hY, add_zsmul]

theorem key_tweak_point_recovery {G : Type*} [AddCommGroup G]
    (G0 Y Y' : G) (tw : ℤ)
    (hY' : Y' = Y + tw • G0) :
    Y' - tw • G0 = Y := by
  rw [hY']
  abel

theorem key_tweak_scalar_recovery (sk sk' tw : ℤ)
    (h : sk' = sk + tw) :
    sk = sk' - tw := by
  omega
