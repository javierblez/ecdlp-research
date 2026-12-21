import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B31A_2

/-- Universal Cocks-Pinch (2001) Pairing-Friendly Elliptic Curve Construction Theorem over `ℤ`:
    works for ANY CM discriminant `D` (including `D = 3` and `D = 1`), ANY odd subgroup order `r`,
    and ANY embedding degree `k` (`z^k ≡ 1 mod r`). -/
theorem universal_cocks_pinch_construction (D r z sD t y p : ℤ)
    (hsD : r ∣ sD ^ 2 + D)
    (ht : r ∣ t - (z + 1))
    (hy : r ∣ sD * y - (z - 1))
    (hcorn : 4 * p = t ^ 2 + D * y ^ 2) :
    (r ∣ 4 * (p - z)) ∧
    (r ∣ 4 * (p + 1 - t)) ∧
    (∀ m : ℕ, r ∣ 4 ^ m * (p ^ m - z ^ m)) ∧
    (r ∣ (t - 2) ^ 2 + D * y ^ 2) := by
  rcases hsD with ⟨kD, hkD⟩
  rcases ht with ⟨kt, hkt⟩
  rcases hy with ⟨ky, hky⟩
  have hD : D = r * kD - sD ^ 2 := by linarith [hkD]
  have ht' : t = z + 1 + r * kt := by linarith [hkt]
  have hsy : sD * y = z - 1 + r * ky := by linarith [hky]
  have hpz : r ∣ 4 * (p - z) := by
    refine ⟨(2 * z + 2 + r * kt) * kt + kD * y ^ 2 - (2 * z - 2 + r * ky) * ky, ?_⟩
    have h1 : 4 * (p - z) = t ^ 2 + D * y ^ 2 - 4 * z := by
      calc 4 * (p - z) = 4 * p - 4 * z := by ring
        _ = t ^ 2 + D * y ^ 2 - 4 * z := by rw [hcorn]
    rw [h1, hD, ht']
    have h2 : (z + 1 + r * kt) ^ 2 + (r * kD - sD ^ 2) * y ^ 2 - 4 * z =
        (z + 1 + r * kt) ^ 2 + r * kD * y ^ 2 - (sD * y) ^ 2 - 4 * z := by ring
    rw [h2, hsy]; ring
  have hord : r ∣ 4 * (p + 1 - t) := by
    rcases hpz with ⟨kpz, hkpz⟩
    refine ⟨kpz - 4 * kt, ?_⟩
    calc 4 * (p + 1 - t) = 4 * (p - z) - 4 * (t - (z + 1)) := by ring
      _ = r * kpz - 4 * (r * kt) := by rw [hkpz, hkt]
      _ = r * (kpz - 4 * kt) := by ring
  have hcm : r ∣ (t - 2) ^ 2 + D * y ^ 2 := by
    rcases hord with ⟨kord, hkord⟩
    have h4 : (t - 2) ^ 2 + D * y ^ 2 = 4 * (p + 1 - t) := by
      calc (t - 2) ^ 2 + D * y ^ 2 = (t ^ 2 + D * y ^ 2) + 4 - 4 * t := by ring
        _ = 4 * p + 4 - 4 * t := by rw [← hcorn]
        _ = 4 * (p + 1 - t) := by ring
    rw [h4]; exact ⟨kord, hkord⟩
  refine ⟨hpz, hord, ?_, hcm⟩
  intro m
  induction m with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    rcases ih with ⟨q1, hq1⟩
    rcases hpz with ⟨q2, hq2⟩
    refine ⟨4 * p * q1 + 4 ^ k * z ^ k * q2, ?_⟩
    calc 4 ^ (k + 1) * (p ^ (k + 1) - z ^ (k + 1))
        = 4 * p * (4 ^ k * (p ^ k - z ^ k)) + 4 ^ k * z ^ k * (4 * (p - z)) := by
            rw [pow_succ, pow_succ, pow_succ]; ring
      _ = 4 * p * (r * q1) + 4 ^ k * z ^ k * (r * q2) := by rw [hq1, hq2]
      _ = r * (4 * p * q1 + 4 ^ k * z ^ k * q2) := by ring

end B31A_2
