import Mathlib.Tactic

namespace ECDLP.R313

/-- Exact parallel worker offset partitioning for multi-core BSGS search. -/
theorem bsgs_parallel_offset {G : Type*} [AddCommGroup G]
    (G0 Q Qw : G) (w Bsize i m j : ℤ)
    (hQw : Qw = Q - (w * Bsize) • G0)
    (hsol : (i * m + j) • G0 = Qw) :
    (w * Bsize + i * m + j) • G0 = Q := by
  calc (w * Bsize + i * m + j) • G0 = (w * Bsize) • G0 + (i * m + j) • G0 := by
        rw [← add_zsmul]; congr 1; ring
    _ = (w * Bsize) • G0 + (Q - (w * Bsize) • G0) := by rw [hsol, hQw]
    _ = Q := by abel

end ECDLP.R313
