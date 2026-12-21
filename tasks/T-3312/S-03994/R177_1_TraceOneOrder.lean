import Mathlib.Tactic.Linarith

/-!
# R177.1: Anomalous-Curve Trace-1 Characterization & Non-Anomalous Barrier
Over `ℤ`, `p + 1 - t = p ↔ t = 1` and `t ≠ 1 → p + 1 - t ≠ p`.
-/

theorem anomalous_trace_one_barrier (p t : ℤ) :
    (p + 1 - t = p ↔ t = 1) ∧ (t ≠ 1 → p + 1 - t ≠ p) := by
  constructor
  · constructor <;> intro h <;> linarith
  · intro hne heq
    apply hne
    linarith
