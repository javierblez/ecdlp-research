import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R142.2: Chinese Remainder Theorem Recombination for Pohlig-Hellman
Given Bezout identity `u * n1 + v * n2 = 1` over `ℤ`, setting `x = d1 + n1 * u * (d2 - d1)`
satisfies both `n1 ∣ (x - d1)` and `n2 ∣ (x - d2)`.
-/

theorem pohlig_crt_recombine
    (n1 n2 u v d1 d2 : ℤ)
    (hbez : u * n1 + v * n2 = 1) :
    n1 ∣ (d1 + n1 * u * (d2 - d1) - d1) ∧
    n2 ∣ (d1 + n1 * u * (d2 - d1) - d2) := by
  constructor
  · refine ⟨u * (d2 - d1), ?_⟩
    ring
  · refine ⟨-v * (d2 - d1), ?_⟩
    calc d1 + n1 * u * (d2 - d1) - d2
        = (u * n1 - 1) * (d2 - d1) := by ring
      _ = (u * n1 - (u * n1 + v * n2)) * (d2 - d1) := by rw [← hbez]
      _ = n2 * (-v * (d2 - d1)) := by ring
