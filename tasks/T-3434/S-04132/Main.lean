import Mathlib

theorem pedersen_binding_relation {G : Type*} [AddCommGroup G] (P H : G) (m1 r1 m2 r2 : ℤ)
    (h : m1 • P + r1 • H = m2 • P + r2 • H) : (m1 - m2) • P = (r2 - r1) • H := by
  rw [sub_smul, sub_smul]
  have h2 : m1 • P + r1 • H - (m2 • P + r2 • H) = 0 := sub_eq_zero.mpr h
  calc m1 • P - m2 • P
      = (m1 • P + r1 • H - (m2 • P + r2 • H)) + (r2 • H - r1 • H) := by abel
    _ = r2 • H - r1 • H := by rw [h2, zero_add]
