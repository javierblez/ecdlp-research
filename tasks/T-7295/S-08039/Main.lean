import Mathlib

namespace ECDLP.R321

/-- Non-anomalous Hasse barrier: for any prime (or integer) `p >= 7`, Hasse's bound
`t^2 <= 4 * p` forces `(t - 1)^2 < p^2`, so `p | (p + 1 - t)` implies `t = 1`. -/
theorem H2 (p t : ℤ) (hp : 7 ≤ p) (ht : t ^ 2 ≤ 4 * p) (hdvd : p ∣ (p + 1 - t)) :
    t = 1 := by
  have hsq : (t - 1) ^ 2 < p ^ 2 := by
    nlinarith [sq_nonneg (t + 2)]
  rcases hdvd with ⟨k, hk⟩
  have hsub : t - 1 = p * (1 - k) := by
    linarith
  have hmul : (t - 1) ^ 2 = p ^ 2 * (1 - k) ^ 2 := by
    rw [hsub]
    ring
  have hp2 : 0 < p ^ 2 := by
    nlinarith
  have hk0 : 1 - k = 0 := by
    by_contra hne
    have hge1 : 1 ≤ (1 - k) ^ 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 1 - k ≤ -1 := by omega
        nlinarith [sq_nonneg (1 - k + 1)]
      · have hge : 1 ≤ 1 - k := by omega
        nlinarith [sq_nonneg (1 - k - 1)]
    have hcontra : p ^ 2 ≤ (t - 1) ^ 2 := by
      rw [hmul]
      nlinarith
    linarith
  have h1 : 1 - k = 0 := hk0
  nlinarith [hsub, h1]

/-- Contrapositive form: any non-anomalous curve (`t != 1`) over `p >= 7` obeying
Hasse's bound `t^2 <= 4 * p` satisfies `not (p | (p + 1 - t))`. -/
theorem H2_non_anomalous (p t : ℤ) (hp : 7 ≤ p) (ht : t ^ 2 ≤ 4 * p) (hne : t ≠ 1) :
    ¬ (p ∣ (p + 1 - t)) := by
  intro hdvd
  exact hne (H2 p t hp ht hdvd)

end ECDLP.R321
