import Mathlib

namespace T0104_R108_2

/-- Pedersen computational binding-to-ECDLP reduction in any `AddCommGroup`:
Any two distinct openings `(m1, r1)` and `(m2, r2)` of the same commitment
`C = m1 • P + r1 • H = m2 • P + r2 • H` yield `(m1 - m2) • P = (r2 - r1) • H`,
extracting `dlog_P(H) = (m1 - m2) / (r2 - r1) mod r`. -/
theorem pedersen_binding_to_dlog {G : Type*} [AddCommGroup G] (P H : G) (m1 m2 r1 r2 : ℤ)
    (h : m1 • P + r1 • H = m2 • P + r2 • H) :
    (m1 - m2) • P = (r2 - r1) • H := by
  calc
    (m1 - m2) • P = (m1 • P + r1 • H) - (m2 • P + r1 • H) := by rw [sub_zsmul]; abel
    _ = (m2 • P + r2 • H) - (m2 • P + r1 • H) := by rw [h]
    _ = (r2 - r1) • H := by rw [sub_zsmul]; abel

end T0104_R108_2
