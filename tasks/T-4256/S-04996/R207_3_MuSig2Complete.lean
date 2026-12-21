import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R207_3

/-- Two-signer MuSig2 aggregated signature completeness over any AddCommGroup:
    ((r1 + c*(a1*x1)) + (b*r2 + c*(a2*x2))) • G0
    = (r1•G0 + b•(r2•G0)) + c•(a1•(x1•G0) + a2•(x2•G0)). -/
theorem musig2_sig_complete {G : Type*} [AddCommGroup G] (G0 : G) (x1 x2 a1 a2 r1 r2 b c : ℤ) :
    ((r1 + c * (a1 * x1)) + (b * r2 + c * (a2 * x2))) • G0 =
    (r1 • G0 + b • (r2 • G0)) + c • (a1 • (x1 • G0) + a2 • (x2 • G0)) := by
  simp only [add_zsmul, mul_zsmul, zsmul_add]
  abel

end R207_3
