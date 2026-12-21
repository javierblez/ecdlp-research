import Mathlib.Tactic.Ring

namespace B07D_2

def bls12_r (u : ℤ) : ℤ := u ^ 4 - u ^ 2 + 1
def bls12_3p (u : ℤ) : ℤ := (u - 1) ^ 2 * bls12_r u + 3 * u

/-- BLS12 Optimal-Ate short Miller-loop eigenvalue congruence: `r(u) ∣ (3*p(u) - 3*u)`,
    establishing `p(u) ≡ u (mod r(u))` so the Optimal-Ate Miller loop has length `|u| ≈ r^(1/4)`. -/
theorem bls12_optimal_ate_loop_u (u : ℤ) :
    bls12_r u ∣ bls12_3p u - 3 * u := by
  refine ⟨(u - 1) ^ 2, ?_⟩
  unfold bls12_3p
  ring

/-- Cyclotomic anti-trace identity: `u^6 + 1 = (u^2 + 1) * r(u)`. -/
theorem bls12_u6_plus_one_factor (u : ℤ) :
    u ^ 6 + 1 = (u ^ 2 + 1) * bls12_r u := by
  unfold bls12_r
  ring

/-- Exact `F_{p^6}` Frobenius anti-trace congruence on BLS12: `r(u) ∣ (3*p(u))^6 + 3^6`
    (i.e. `p(u)^6 ≡ -1 (mod r(u))`, yielding inversion-free cyclotomic conjugation in `F_{p^12}`). -/
theorem bls12_p6_anti_trace (u : ℤ) :
    bls12_r u ∣ (bls12_3p u) ^ 6 + 729 := by
  set r := bls12_r u
  set q := (u - 1) ^ 2
  have hp : bls12_3p u = q * r + 3 * u := rfl
  have hu6 : (3 * u) ^ 6 + 729 = 729 * (u ^ 2 + 1) * r := by
    have := bls12_u6_plus_one_factor u
    calc
      (3 * u) ^ 6 + 729 = 729 * (u ^ 6 + 1) := by ring
      _ = 729 * ((u ^ 2 + 1) * r) := by rw [this]
      _ = 729 * (u ^ 2 + 1) * r := by ring
  refine ⟨q ^ 6 * r ^ 5 + 18 * q ^ 5 * u * r ^ 4 + 135 * q ^ 4 * u ^ 2 * r ^ 3 +
          540 * q ^ 3 * u ^ 3 * r ^ 2 + 1215 * q ^ 2 * u ^ 4 * r + 1458 * q * u ^ 5 +
          729 * (u ^ 2 + 1), ?_⟩
  rw [hp]
  calc
    (q * r + 3 * u) ^ 6 + 729
        = r * (q ^ 6 * r ^ 5 + 18 * q ^ 5 * u * r ^ 4 + 135 * q ^ 4 * u ^ 2 * r ^ 3 +
            540 * q ^ 3 * u ^ 3 * r ^ 2 + 1215 * q ^ 2 * u ^ 4 * r + 1458 * q * u ^ 5) +
          ((3 * u) ^ 6 + 729) := by ring
    _ = r * (q ^ 6 * r ^ 5 + 18 * q ^ 5 * u * r ^ 4 + 135 * q ^ 4 * u ^ 2 * r ^ 3 +
            540 * q ^ 3 * u ^ 3 * r ^ 2 + 1215 * q ^ 2 * u ^ 4 * r + 1458 * q * u ^ 5) +
          729 * (u ^ 2 + 1) * r := by rw [hu6]
    _ = r * (q ^ 6 * r ^ 5 + 18 * q ^ 5 * u * r ^ 4 + 135 * q ^ 4 * u ^ 2 * r ^ 3 +
            540 * q ^ 3 * u ^ 3 * r ^ 2 + 1215 * q ^ 2 * u ^ 4 * r + 1458 * q * u ^ 5 +
            729 * (u ^ 2 + 1)) := by ring

end B07D_2
