import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R159.2: Montgomery REDC Exact Limb-Clearing Divisibility
Over `ℤ`, if `N * Np + 1 = R * k` and `m = (T * Np) % R`, then `R ∣ (T + m * N)`.
-/

theorem montgomery_redc_exact_div (T R N Np k m : ℤ)
    (hinv : N * Np + 1 = R * k) (hm : m = (T * Np) % R) :
    R ∣ (T + m * N) := by
  have hsub : T * Np - m = R * ((T * Np) / R) := by
    rw [hm, Int.emod_def]
    ring
  refine ⟨T * k - ((T * Np) / R) * N, ?_⟩
  calc T + m * N
      = T * (N * Np + 1) - (T * Np - m) * N := by ring
    _ = T * (R * k) - (R * ((T * Np) / R)) * N := by rw [hinv, hsub]
    _ = R * (T * k - ((T * Np) / R) * N) := by ring
