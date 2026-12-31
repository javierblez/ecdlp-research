-- T-10617: Lean 4 parallel $G_6$-orbit work conservation (`ECDLP.R1014.H3`)
import Mathlib
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace ECDLP.R1014

/-- Parallel $G_6$-orbit work conservation: if $P$ processors each perform $T_{\mathrm{wall}}$
steps on $N_6 = (r-1)/6$ non-identity $G_6$-orbits with total work $W = P \cdot T_{\mathrm{wall}}$
satisfying $W^2 \ge N_6$, then $6 P^2 T_{\mathrm{wall}}^2 \ge r - 1$. -/
theorem H3 {P T_wall N6 r : ℕ} (hp : 1 ≤ P) (hn6 : N6 = (r - 1) / 6) (hdiv : r % 6 = 1)
  (hwork : (P * T_wall) ^ 2 ≥ N6) :
    6 * P ^ 2 * T_wall ^ 2 ≥ r - 1 := by
  have h1 : P ^ 2 * T_wall ^ 2 ≥ N6 := by
    calc
      P ^ 2 * T_wall ^ 2 = (P * T_wall) ^ 2 := by ring
      _ ≥ N6 := hwork

  have h2 : 6 * (P ^ 2 * T_wall ^ 2) ≥ 6 * N6 := by
    exact Nat.mul_le_mul_left 6 h1

  have h3 : 6 * N6 = r - 1 := by
    have h4 : r % 6 = 1 := hdiv
    have h5 : r ≥ 1 := by
      omega
    have h6 : (r - 1) % 6 = 0 := by
      omega
    have h7 : 6 * ((r - 1) / 6) = r - 1 := by
      have h8 : 6 ∣ (r - 1) := by
        omega
      have h9 : 6 * ((r - 1) / 6) = r - 1 := by
        rw [← Nat.div_mul_cancel h8]
        <;> ring_nf
        <;> omega
      exact h9
    calc
      6 * N6 = 6 * ((r - 1) / 6) := by rw [hn6]
      _ = r - 1 := h7

  calc
    6 * P ^ 2 * T_wall ^ 2 = 6 * (P ^ 2 * T_wall ^ 2) := by ring
    _ ≥ 6 * N6 := h2
    _ = r - 1 := h3

/-- Main theorem composing H3. -/
theorem main : ∀ (P T_wall N6 r : ℕ), 1 ≤ P → N6 = (r - 1) / 6 → r % 6 = 1 →
    (P * T_wall) ^ 2 ≥ N6 → 6 * P ^ 2 * T_wall ^ 2 ≥ r - 1 := by
  intro P T_wall N6 r hp hn6 hdiv hwork
  exact H3 hp hn6 hdiv hwork
