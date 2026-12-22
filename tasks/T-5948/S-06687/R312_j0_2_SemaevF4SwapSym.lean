import Mathlib.Tactic

namespace ECDLP.R312J0

def res22 {R : Type*} [CommRing R] (a1 b1 c1 a2 b2 c2 : R) : R :=
  (a1 * c2 - a2 * c1) ^ 2 - (a1 * b2 - a2 * b1) * (b1 * c2 - b2 * c1)

/-- Pair-swap symmetry `res22(p1, p2) = res22(p2, p1)` of Semaev's `f_4` resultant construction. -/
theorem j0_semaev_f4_swap_sym {R : Type*} [CommRing R] (a1 b1 c1 a2 b2 c2 : R) :
    res22 a1 b1 c1 a2 b2 c2 = res22 a2 b2 c2 a1 b1 c1 := by
  unfold res22
  ring

end ECDLP.R312J0
