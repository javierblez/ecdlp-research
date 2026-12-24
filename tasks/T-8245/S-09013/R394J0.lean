import Mathlib.Tactic

namespace ECDLP.R394J0

theorem H1 (p t y : ℤ) (h : 4 * p = t ^ 2 + 3 * y ^ 2) :
    4 * (t ^ 2 + t ^ 2) + 2 * ((t + 3 * y) ^ 2 + (t - 3 * y) ^ 2) = 48 * p ∧
    2 ∣ (t - y) := by
  constructor
  · have h1 :
        4 * (t ^ 2 + t ^ 2) + 2 * ((t + 3 * y) ^ 2 + (t - 3 * y) ^ 2)
          = 12 * (t ^ 2 + 3 * y ^ 2) := by
      ring
    rw [h1, ← h]
    ring
  · rcases Int.even_or_odd t with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases Int.even_or_odd y with ⟨b, hb⟩ | ⟨b, hb⟩
    · refine ⟨a - b, ?_⟩
      rw [ha, hb]
      ring
    · exfalso
      rw [ha, hb] at h
      ring_nf at h
      omega
    · exfalso
      rw [ha, hb] at h
      ring_nf at h
      omega
    · refine ⟨a - b, ?_⟩
      rw [ha, hb]
      ring

end ECDLP.R394J0
