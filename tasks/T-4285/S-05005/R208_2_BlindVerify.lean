import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R208_2

/-- Blind Schnorr unblinded signature verification over any AddCommGroup:
    given s = k + c*sk, s' = s + a, c = c' + b, R = k•G0, Y = sk•G0,
    and R' = R + a•G0 + b•Y, we have s'•G0 = R' + c'•Y. -/
theorem blind_schnorr_verify {G : Type*} [AddCommGroup G] (G0 Y R R' : G) (k sk a b c c' s s' : ℤ)
    (hs : s = k + c * sk) (hs' : s' = s + a) (hc : c = c' + b)
    (hR : R = k • G0) (hY : Y = sk • G0) (hR' : R' = R + a • G0 + b • Y) :
    s' • G0 = R' + c' • Y := by
  rw [hs', hs, hc, hR', hR, hY]
  simp only [add_zsmul, mul_zsmul]
  abel

end R208_2
