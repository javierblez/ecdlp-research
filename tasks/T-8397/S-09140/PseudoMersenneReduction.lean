import Mathlib.Tactic

/-!
# T-8397 companion: pseudo-Mersenne two-stage reduction congruence and bound

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R404J0`
proving `ECDLP.R404J0.H1`: for `c ≥ 1`, `c^2 + 2c < B`,
`x0 + c*x1 = s0 + s1*B` with `0 ≤ s0 < B` and `0 ≤ s1 ≤ c`,
`(B - c) ∣ ((x0 + x1*B) - (s0 + c*s1))` and
`0 ≤ s0 + c*s1 < 2*(B - c)`.
-/

namespace ECDLP.R404J0

/-- **T-8397 target theorem `ECDLP.R404J0.H1`**: pseudo-Mersenne two-stage
reduction divisibility and tight final-range bound. -/
theorem H1 (B c x0 x1 s0 s1 : ℤ)
    (hc : 1 ≤ c)
    (hB : c ^ 2 + 2 * c < B)
    (hx : x0 + c * x1 = s0 + s1 * B)
    (hs0 : 0 ≤ s0 ∧ s0 < B)
    (hs1 : 0 ≤ s1 ∧ s1 ≤ c) :
    (B - c) ∣ ((x0 + x1 * B) - (s0 + c * s1)) ∧
    0 ≤ s0 + c * s1 ∧ s0 + c * s1 < 2 * (B - c) := by
  have hcpos : 0 < c := by linarith
  have hBpos : 0 < B := by
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    linarith
  have hdiv : (B - c) ∣ ((x0 + x1 * B) - (s0 + c * s1)) := by
    refine ⟨x1 + s1, ?_⟩
    linear_combination hx
  have hlow : 0 ≤ s0 + c * s1 := by
    have h1 : 0 ≤ c * s1 := mul_nonneg (by linarith) hs1.1
    linarith [hs0.1]
  have hupper : s0 + c * s1 < 2 * (B - c) := by
    have hcs : c * s1 ≤ c ^ 2 := by
      have := mul_le_mul_of_nonneg_left hs1.2 (le_of_lt hcpos)
      simpa [pow_two, mul_comm] using this
    linarith [hs0.2, hB, hcs]
  exact ⟨hdiv, hlow, hupper⟩

/-- Congruence form of the two-stage reduction: the final value is congruent
to the original 512-bit value modulo `p = B - c`. -/
theorem H1_modEq (B c x0 x1 s0 s1 : ℤ)
    (hc : 1 ≤ c)
    (hB : c ^ 2 + 2 * c < B)
    (hx : x0 + c * x1 = s0 + s1 * B)
    (hs0 : 0 ≤ s0 ∧ s0 < B)
    (hs1 : 0 ≤ s1 ∧ s1 ≤ c) :
    s0 + c * s1 ≡ x0 + x1 * B [ZMOD (B - c)] := by
  rw [Int.modEq_iff_dvd]
  exact (H1 B c x0 x1 s0 s1 hc hB hx hs0 hs1).1

end ECDLP.R404J0
