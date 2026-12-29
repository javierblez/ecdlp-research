import Mathlib.Tactic

namespace ECDLP.MordellLift

/-- Canonical Mordell lift parameter of an integer representative
`(X, Y)` of a point on `y^2 = x^3 + b`. -/
def liftB (X Y : ℤ) : ℤ := Y ^ 2 - X ^ 3

/-- If the representative lies on `y^2 = x^3 + b` modulo `p`, then the
lift parameter satisfies `B ≡ b (mod p)`. -/
theorem liftB_congr {p b X Y : ℤ}
    (h : p ∣ Y ^ 2 - (X ^ 3 + b)) : p ∣ liftB X Y - b := by
  have : liftB X Y - b = Y ^ 2 - (X ^ 3 + b) := by
    unfold liftB; ring
  rw [this]; exact h

/-- Discriminant of the lifted Mordell curve `y^2 = x^3 + B`:
`Δ = -16 (4·0³ + 27 B²) = -432 B²`. -/
theorem discriminant_eq (B : ℤ) :
    -16 * (4 * (0 : ℤ) ^ 3 + 27 * B ^ 2) = -432 * B ^ 2 := by ring

/-- A nonzero lift parameter forces `|Δ| = 432 B² ≥ 432`. -/
theorem discriminant_abs_ge {B : ℤ} (hB : B ≠ 0) :
    432 ≤ 432 * B ^ 2 := by
  have h : B ≥ 1 ∨ B ≤ -1 := by omega
  rcases h with h | h <;> nlinarith

/-- The endomorphism scalar relation `λ² + λ + 1 ≡ 0 (mod r)` (the
`φ(P) = [λ]P` eigenvalue condition on a prime-order `j = 0` curve)
implies `λ³ ≡ 1 (mod r)`. -/
theorem cube_eq_one_of_quad {r lam : ℤ}
    (h : r ∣ lam ^ 2 + lam + 1) : r ∣ lam ^ 3 - 1 := by
  have hfactor : lam ^ 3 - 1 = (lam - 1) * (lam ^ 2 + lam + 1) := by ring
  rw [hfactor]
  exact Dvd.dvd.mul_left h (lam - 1)

end ECDLP.MordellLift
