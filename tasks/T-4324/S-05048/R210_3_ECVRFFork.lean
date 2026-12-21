import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R210_3

/-- Two-transcript Chaum-Pedersen DLEQ forking soundness for RFC 9381 ECVRF
    over any AddCommGroup. -/
theorem ecvrf_dleq_fork_sound {G : Type*} [AddCommGroup G] (G0 H0 Y Gamma U V : G)
    (s1 s2 c1 c2 : ℤ)
    (hg1 : s1 • G0 = U + c1 • Y) (hg2 : s2 • G0 = U + c2 • Y)
    (hh1 : s1 • H0 = V + c1 • Gamma) (hh2 : s2 • H0 = V + c2 • Gamma) :
    (s1 - s2) • G0 = (c1 - c2) • Y ∧ (s1 - s2) • H0 = (c1 - c2) • Gamma := by
  constructor
  · rw [sub_zsmul, sub_zsmul, hg1, hg2]; abel
  · rw [sub_zsmul, sub_zsmul, hh1, hh2]; abel

end R210_3
