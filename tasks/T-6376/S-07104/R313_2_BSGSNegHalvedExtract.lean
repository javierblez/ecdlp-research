import Mathlib.Tactic

namespace ECDLP.R313

/-- Exact `{P, -P}` negation-halved BSGS mirror collision extraction `(i*m - j) • G0 = Q`. -/
theorem bsgs_neg_halved_extract {G : Type*} [AddCommGroup G]
    (G0 Q B M Gs : G) (i j m : ℤ)
    (hB : B = j • G0) (hM : M = m • G0)
    (hGs : Gs = Q - i • M) (hcol : -B = Gs) :
    (i * m - j) • G0 = Q := by
  calc (i * m - j) • G0 = i • M + (-B) := by rw [sub_zsmul, mul_zsmul, hM, hB]
    _ = i • M + (Q - i • M) := by rw [hcol, hGs]
    _ = Q := by abel

end ECDLP.R313
