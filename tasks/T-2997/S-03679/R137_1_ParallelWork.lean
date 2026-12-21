import Mathlib.Tactic.Linarith

/-!
# R137.1: van Oorschot-Wiener Parallel Pollard-Rho Work Conservation
If `M` parallel processors achieve per-processor collision time `T_coll` with `M * T_coll = W_seq`
and distinguished-point tail `D`, then total work `M * (T_coll + D) = W_seq + M * D`.
-/

theorem pollard_parallel_work_conservation
    (M T_coll D W_seq : ℕ)
    (hseq : M * T_coll = W_seq) :
    M * (T_coll + D) = W_seq + M * D := by
  rw [mul_add, hseq]
