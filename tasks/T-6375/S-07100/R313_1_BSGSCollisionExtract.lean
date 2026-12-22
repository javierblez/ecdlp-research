import Mathlib.Tactic

namespace ECDLP.R313

/-- Exact Shanks Baby-Step Giant-Step (BSGS) collision discrete-log extraction `(i*m + j) • G0 = Q`. -/
theorem bsgs_collision_extract {G : Type*} [AddCommGroup G]
    (G0 Q B M Gs : G) (i j m k : ℤ)
    (hQ : Q = k • G0) (hB : B = j • G0) (hM : M = m • G0)
    (hGs : Gs = Q - i • M) (hcol : B = Gs) :
    ((i * m + j) • G0 = Q) ∧ ((i * m + j - k) • G0 = 0) := by
  have h1 : (i * m + j) • G0 = Q := by
    calc (i * m + j) • G0 = i • M + B := by rw [add_zsmul, mul_zsmul, hM, hB]
      _ = i • M + (Q - i • M) := by rw [hcol, hGs]
      _ = Q := by abel
  refine ⟨h1, ?_⟩
  rw [sub_zsmul, h1, hQ]
  abel

end ECDLP.R313
