import Mathlib.Tactic.Ring

namespace B08H_2

def eisNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- Opposite quadratic-twist pair conservation across all three twist pairs of `j = 0`. -/
theorem j0_three_twist_pairs_sum (c d : ℤ) :
    let p := eisNorm c d
    (eisNorm (c - 1) d + eisNorm (c + 1) d = 2 * (p + 1)) ∧
    (eisNorm c (d - 1) + eisNorm c (d + 1) = 2 * (p + 1)) ∧
    (eisNorm (c - 1) (d - 1) + eisNorm (c + 1) (d + 1) = 2 * (p + 1)) := by
  unfold eisNorm
  dsimp only
  refine ⟨by ring, by ring, by ring⟩

/-- Exact second-moment order conservation across all 6 sextic twists of `j = 0`:
    `∑_{u ∈ G_6} #E_u(F_p)^2 = 6 * (p^2 + 4*p + 1)`. -/
theorem j0_six_twists_order_sq_sum (c d : ℤ) :
    let p := eisNorm c d
    eisNorm (c - 1) d ^ 2 + eisNorm (c + 1) d ^ 2 +
    eisNorm c (d - 1) ^ 2 + eisNorm c (d + 1) ^ 2 +
    eisNorm (c - 1) (d - 1) ^ 2 + eisNorm (c + 1) (d + 1) ^ 2 =
    6 * (p ^ 2 + 4 * p + 1) := by
  unfold eisNorm
  dsimp only
  ring

/-- Trace-lattice identities for the three twist-pair traces `t1 = 2c - d`, `t2 = 2d - c`, `t3 = c + d`:
    `t1 + t2 = t3`, `t1 - t2 = 3*(c - d)`, and `t1^2 + t2^2 + t3^2 = 6*p`. -/
theorem j0_twist_trace_lattice (c d : ℤ) :
    let t1 := 2 * c - d
    let t2 := 2 * d - c
    let t3 := c + d
    (t1 + t2 = t3) ∧
    (t1 - t2 = 3 * (c - d)) ∧
    (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 = 6 * eisNorm c d) := by
  unfold eisNorm
  dsimp only
  refine ⟨by ring, by ring, by ring⟩

end B08H_2
