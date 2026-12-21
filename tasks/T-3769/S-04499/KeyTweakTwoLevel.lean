import Mathlib

theorem key_tweak_two_level {G : Type*} [AddCommGroup G]
    (G0 : G) (sk t1 t2 : ℤ) :
    ((sk + t1) + t2) • G0 = sk • G0 + (t1 + t2) • G0 := by
  rw [add_assoc, add_zsmul]
