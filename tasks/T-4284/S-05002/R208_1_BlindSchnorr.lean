import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R208_1

/-- Blind Schnorr commitment blinding identity:
    if R = k•G0 and R' = R + a•G0 + b•Y, then R' = (k + a)•G0 + b•Y. -/
theorem blind_schnorr_commit {G : Type*} [AddCommGroup G] (G0 Y R R' : G) (k sk a b : ℤ)
    (hR : R = k • G0) (_hY : Y = sk • G0) (hR' : R' = R + a • G0 + b • Y) :
    R' = (k + a) • G0 + b • Y := by
  rw [hR', hR, add_zsmul]

end R208_1
