import Mathlib.Tactic.Ring

namespace B32D_1

/-- Universal `BW6` (`k = 6, j = 0`, El Housni-Guillevic 2020) Hard-Part Final Exponentiation
    & Odd-Shift Integrality Theorem over `ℤ`. -/
theorem universal_bw6_hard_part_final_exp (u r a b t y p : ℤ)
    (hr : 3 * r = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u)
    (ht : t = (u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3) + a * r)
    (hy : 3 * y = (u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3) + 3 * b * r)
    (hp : 4 * p = t ^ 2 + 3 * y ^ 2) :
    let W := u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 2
    let Q := u ^ 4 - 4 * u ^ 3 + 7 * u ^ 2 - 6 * u + 3
    let K4 := 4 * Q + 2 * (a + b) * (W + 1) + (a ^ 2 + 3 * b ^ 2) * r
    (4 * (p - W) = K4 * r) ∧
    (4 * (p ^ 2 - p + 1) = r * (K4 * p + (K4 * (W - 1) + 12 * Q))) ∧
    (a % 2 = 1 → b % 2 = 1 → 4 ∣ K4) := by
  intro W Q K4
  have hW : W ^ 2 - W + 1 = Q * (3 * r) := by
    rw [hr]; dsimp only [W, Q]; ring
  have h12p : 12 * p = 3 * t ^ 2 + (3 * y) ^ 2 := by
    calc 12 * p = 3 * (4 * p) := by ring
      _ = 3 * (t ^ 2 + 3 * y ^ 2) := by rw [hp]
      _ = 3 * t ^ 2 + (3 * y) ^ 2 := by ring
  have h12diff : 12 * (p - W) = 3 * (K4 * r) := by
    have htW : t = (W + 1) + a * r := by dsimp only [W]; rw [ht]; ring
    have hyW : 3 * y = (W + 1) + 3 * b * r := by dsimp only [W]; rw [hy]; ring
    calc 12 * (p - W) = 12 * p - 12 * W := by ring
      _ = 3 * ((W + 1) + a * r) ^ 2 + ((W + 1) + 3 * b * r) ^ 2 - 12 * W := by rw [h12p, htW, hyW]
      _ = 4 * (W ^ 2 - W + 1) + (6 * (a + b) * (W + 1) + 3 * (a ^ 2 + 3 * b ^ 2) * r) * r := by ring
      _ = 4 * (Q * (3 * r)) + (6 * (a + b) * (W + 1) + 3 * (a ^ 2 + 3 * b ^ 2) * r) * r := by rw [hW]
      _ = 3 * (K4 * r) := by dsimp only [K4]; ring
  have h4diff : 4 * (p - W) = K4 * r := by
    have h3 : (3 : ℤ) ≠ 0 := by decide
    apply mul_left_cancel₀ h3
    calc 3 * (4 * (p - W)) = 12 * (p - W) := by ring
      _ = 3 * (K4 * r) := h12diff
  refine ⟨h4diff, ?_, ?_⟩
  · calc 4 * (p ^ 2 - p + 1)
        = (4 * (p - W)) * (p + W - 1) + 4 * (W ^ 2 - W + 1) := by ring
      _ = (K4 * r) * (p + W - 1) + 4 * (Q * (3 * r)) := by rw [h4diff, hW]
      _ = r * (K4 * p + (K4 * (W - 1) + 12 * Q)) := by ring
  · intro ha hb
    have ha' : ∃ ka, a = 2 * ka + 1 := ⟨a / 2, by omega⟩
    have hb' : ∃ kb, b = 2 * kb + 1 := ⟨b / 2, by omega⟩
    rcases ha' with ⟨ka, rfl⟩
    rcases hb' with ⟨kb, rfl⟩
    refine ⟨Q + (ka + kb + 1) * (W + 1) + (ka ^ 2 + ka + 3 * kb ^ 2 + 3 * kb + 1) * r, ?_⟩
    dsimp only [K4]; ring

end B32D_1
