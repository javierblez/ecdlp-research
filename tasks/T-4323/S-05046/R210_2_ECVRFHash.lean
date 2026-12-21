import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R210_2

/-- RFC 9381 ECVRF hash-to-curve DLEQ verification equation over any AddCommGroup:
    Gamma = sk•H0, V = k•H0, s = k + c*sk -> s•H0 = V + c•Gamma. -/
theorem ecvrf_hash_verify {G : Type*} [AddCommGroup G] (H0 Gamma V : G) (sk k c s : ℤ)
    (hGam : Gamma = sk • H0) (hV : V = k • H0) (hs : s = k + c * sk) :
    s • H0 = V + c • Gamma := by
  rw [hs, add_zsmul, mul_zsmul, ← hV, ← hGam]

end R210_2
