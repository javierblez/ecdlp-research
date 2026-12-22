import Mathlib.Tactic

namespace ECDLP.R278

/-- Dual-base LSAG linkable ring-signature closure:
    setting `s = r - c * d` satisfies both `s • P + c • Q = r • P` and `s • H + c • I = r • H`. -/
theorem lsag_ring_closure {G : Type*} [AddCommGroup G]
    (P H Q I : G) (d r c s : ℤ)
    (hQ : Q = d • P) (hI : I = d • H) (hs : s = r - c * d) :
    (s • P + c • Q = r • P) ∧ (s • H + c • I = r • H) := by
  refine ⟨?_, ?_⟩
  · rw [hs, hQ, sub_zsmul, ← mul_zsmul]; abel
  · rw [hs, hI, sub_zsmul, ← mul_zsmul]; abel

end ECDLP.R278
