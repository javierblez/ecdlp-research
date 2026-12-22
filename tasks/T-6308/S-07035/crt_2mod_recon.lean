import Mathlib.Tactic
import Mathlib.Data.Int.ModEq

/-!
Two-modulus Chinese Remainder reconstruction from a Bezout identity.
If s*m1 + t*m2 = 1, then
  x = a1*(t*m2) + a2*(s*m1)
satisfies x ≡ a1 (mod m1) and x ≡ a2 (mod m2).
-/

/-- Bezout reconstruction for two moduli. -/
theorem crt_2mod_recon (m1 m2 a1 a2 s t : ℤ) (h : s * m1 + t * m2 = 1) :
    Int.ModEq m1 (a1 * (t * m2) + a2 * (s * m1)) a1 ∧
      Int.ModEq m2 (a1 * (t * m2) + a2 * (s * m1)) a2 := by
  have h1 : t * m2 = 1 - s * m1 := by linarith
  have h2 : s * m1 = 1 - t * m2 := by linarith
  constructor
  · rw [Int.modEq_iff_dvd]
    refine ⟨a1 * s - a2 * s, ?_⟩
    rw [h1]
    ring
  · rw [Int.modEq_iff_dvd]
    refine ⟨a2 * t - a1 * t, ?_⟩
    rw [h2]
    ring
