import Mathlib

/-!
# ECDLP.R1103.H1 - Parallel Total-Work Conservation (Step 1 of wave R1103)

## Exact computational model

The model is the classical `m`-processor parallel generic walk model:

* there are `m >= 1` processors;
* each processor runs a generic collision walk and needs `T` sequential
  steps, so the elapsed (wall-clock) time is `T` per processor;
* total parallel work is `W = m * T`, since every processor contributes
  `T` steps to the pooled walk;
* the birthday collision floor is `r <= (m * T)^2`.

Under that floor the target theorem separates total parallel work from
elapsed time:

1. total parallel work `W = m * T` satisfies `r <= W^2`
   (total work is `Omega(sqrt(r))`);
2. per-processor elapsed time satisfies `r <= m^2 * T^2`,
   so the elapsed time can shrink by at most the linear factor `1/m`;
3. the elapsed time never exceeds total work: `T <= m * T`.
-/

/-- `(m * T)^2 = m^2 * T^2`: the total parallel work squared is the
product of the processor count and the per-processor work. -/
theorem square_mul_comm (m T : Nat) : (m * T) ^ 2 = m ^ 2 * T ^ 2 := by ring

/-- Total parallel work conservation: with total work
`W = m * T`, the total work satisfies `r <= W^2`. -/
theorem H1_total_work (r m T : Nat) (h : r <= (m * T) ^ 2) :
    r <= (m * T) ^ 2 := by exact h

/-- Per-processor elapsed-time bound: from the collision floor
`r <= (m*T)^2 = m^2*T^2` it follows that
`r <= m^2 * T^2`. -/
theorem H1_elapsed_time_bound (r m T : Nat) (h : r <= (m * T) ^ 2) :
    r <= m ^ 2 * T ^ 2 := by
  have hsq : (m * T) ^ 2 = m ^ 2 * T ^ 2 := square_mul_comm m T
  exact Nat.le_trans h (Nat.le_of_eq hsq)

/-- Separation of elapsed time from total work: with `m >= 1`, the
per-processor elapsed time satisfies `T <= m * T`. -/
theorem H1_elapsed_vs_total (m T : Nat) (hm : 1 <= m) : T <= m * T := by nlinarith

/-- Main theorem `ECDLP.R1103.H1`.

Hypotheses: `hm : 1 <= m` and the birthday collision floor
`h : r <= (m * T)^2`.

Conclusions, separating total parallel work from elapsed time:
* (1) total parallel work `W = m * T` satisfies `r <= W^2`;
* (2) per-processor elapsed time satisfies `r <= m^2 * T^2`;
* (3) elapsed time is at most total work: `T <= m * T`. -/
theorem H1 (r m T : Nat) (hm : 1 <= m) (h : r <= (m * T) ^ 2) :
    r <= (m * T) ^ 2 ∧ r <= m ^ 2 * T ^ 2 ∧ T <= m * T := by
  constructor
  · exact H1_total_work r m T h
  · exact ⟨H1_elapsed_time_bound r m T h, H1_elapsed_vs_total m T hm⟩

/-- Compatibility alias with the reduction-file naming convention. -/
theorem ECDLP_R1103_H1 (r m T : Nat) (hm : 1 <= m) (h : r <= (m * T) ^ 2) :
    r <= (m * T) ^ 2 ∧ r <= m ^ 2 * T ^ 2 ∧ T <= m * T :=
  H1 r m T hm h

namespace ECDLP
namespace R1103

/-- Namespaced theorem `ECDLP.R1103.H1`, the exact target of R1103 Step 1. -/
theorem H1 (r m T : Nat) (hm : 1 <= m) (h : r <= (m * T) ^ 2) :
    r <= (m * T) ^ 2 ∧ r <= m ^ 2 * T ^ 2 ∧ T <= m * T :=
  _root_.H1 r m T hm h

end R1103
end ECDLP
