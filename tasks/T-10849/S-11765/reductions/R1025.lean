-- T-10849 / reductions/R1025.lean
-- R1025 Step 1: Eisenstein Frobenius Cornacchia & sextic-twist trace-square conservation (`ECDLP.R1025.H1`)
--
-- For any Eisenstein Frobenius integer π = u + vω ∈ ℤ[ω] with norm p = N(π) = u² - uv + v²
-- and trace t = Tr(π) = 2u - v, prove ECDLP.R1025.H1:
--   (1) 4p = t² + 3v²                (Cornacchia CM norm identity)
--   (2) p + 1 - t = N(π - 1)          (prime-order norm identity)
--   (3) t² + (u + v)² + (u - 2v)² = 6p  (sextic-twist trace-square conservation)
--
-- All three are pure integer polynomial identities, valid for arbitrary u, v ∈ ℤ
-- (hence for every prime-order j = 0 CM curve E_b/𝔽_p : y² = x³ + b with
--  p = 2^k - c ≡ 1 mod 3). No curve axioms or primality assumptions are needed.
--
-- Zero `sorry`, zero custom axioms. `import Mathlib.Tactic` only.

import Mathlib.Tactic

namespace ECDLP.R1025

/-- H1.(1) Cornacchia CM norm identity: for π = u + vω with p = N(π) = u² - uv + v²
and trace t = 2u - v, 4p = t² + 3v². -/
theorem H1_cornacchia_norm {u v : ℤ} :
    4 * (u * u - u * v + v * v) = (2 * u - v) ^ 2 + 3 * v ^ 2 := by
  ring_nf

/-- H1.(2) Prime-order norm identity: p + 1 - t = N(π - 1) = (u - 1)² - (u - 1)v + v². -/
theorem H1_prime_order_norm {u v : ℤ} :
    (u * u - u * v + v * v) + 1 - (2 * u - v) = (u - 1) ^ 2 - (u - 1) * v + v * v := by
  ring_nf

/-- H1.(3) Sextic-twist trace-square conservation across the three unsigned G₆-unit traces:
t² + (u + v)² + (u - 2v)² = 6p. -/
theorem H1_trace_square_conservation {u v : ℤ} :
    (2 * u - v) ^ 2 + (u + v) ^ 2 + (u - 2 * v) ^ 2 = 6 * (u * u - u * v + v * v) := by
  ring_nf

/-- H1 (combined): all three Eisenstein Frobenius Cornacchia / trace-square identities. -/
theorem H1 {u v : ℤ} :
    (4 * (u * u - u * v + v * v) = (2 * u - v) ^ 2 + 3 * v ^ 2) ∧
    ((u * u - u * v + v * v) + 1 - (2 * u - v) = (u - 1) ^ 2 - (u - 1) * v + v * v) ∧
    ((2 * u - v) ^ 2 + (u + v) ^ 2 + (u - 2 * v) ^ 2 = 6 * (u * u - u * v + v * v)) := by
  have h₁ : 4 * (u * u - u * v + v * v) = (2 * u - v) ^ 2 + 3 * v ^ 2 := by ring_nf
  have h₂ : (u * u - u * v + v * v) + 1 - (2 * u - v) = (u - 1) ^ 2 - (u - 1) * v + v * v := by ring_nf
  have h₃ : (2 * u - v) ^ 2 + (u + v) ^ 2 + (u - 2 * v) ^ 2 = 6 * (u * u - u * v + v * v) := by ring_nf
  exact ⟨h₁, ⟨h₂, h₃⟩⟩

end ECDLP.R1025
