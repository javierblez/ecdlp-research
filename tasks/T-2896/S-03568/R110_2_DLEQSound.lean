import Mathlib

namespace T0104_R110_2

/-- Chaum-Pedersen DLEQ special soundness in any `AddCommGroup`:
two accepting transcripts `(A, B, e1, s1)` and `(A, B, e2, s2)` with the same commitments `(A, B)`
extract the shared discrete logarithm witness `x = (s1 - s2) / (e1 - e2)` for both bases `P` and `H`. -/
theorem dleq_special_soundness {G : Type*} [AddCommGroup G] (P H X Y A B : G) (e1 e2 s1 s2 : ℤ)
    (h1P : s1 • P = A + e1 • X) (h1H : s1 • H = B + e1 • Y)
    (h2P : s2 • P = A + e2 • X) (h2H : s2 • H = B + e2 • Y) :
    (s1 - s2) • P = (e1 - e2) • X ∧ (s1 - s2) • H = (e1 - e2) • Y := by
  constructor
  · rw [sub_zsmul, sub_zsmul, h1P, h2P]; abel
  · rw [sub_zsmul, sub_zsmul, h1H, h2H]; abel

end T0104_R110_2
