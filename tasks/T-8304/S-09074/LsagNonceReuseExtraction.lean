import Mathlib.Tactic

/-!
# T-8304 companion: LSAG special-soundness rewinding and nonce-reuse key extraction

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R364`
proving `ECDLP.R364.H3`: two ring-closing LSAG responses `(c0,s0)` and
`(c0',s0')` sharing the same nonce `alpha` and satisfying
`(c0' - c0) * inv ≡ 1 (mod r)` yield
`r | (x0 - (s0 - s0') * inv)`, so `x0 ≡ (s0 - s0') * inv (mod r)`.
-/

namespace ECDLP.R364

/-- **T-8304 target theorem `ECDLP.R364.H3`**: LSAG special-soundness rewinding
and nonce-reuse secret-key extraction.  Assumptions `h1 : r | (s0 - (alpha -
c0*x0))` and `h2 : r | (s0' - (alpha - c0'*x0))` say both transcripts close
the G-ring with the same nonce `alpha`; `hinv : r | ((c0' - c0) * inv - 1)`
says `inv` inverts the challenge difference modulo `r`. -/
theorem H3 (r c0 c0' s0 s0' alpha x0 inv : ℤ)
    (h1 : r ∣ (s0 - (alpha - c0 * x0)))
    (h2 : r ∣ (s0' - (alpha - c0' * x0)))
    (hinv : r ∣ ((c0' - c0) * inv - 1)) :
    r ∣ (x0 - (s0 - s0') * inv) := by
  have hA : r ∣ (s0 - (alpha - c0 * x0)) - (s0' - (alpha - c0' * x0)) :=
    dvd_sub h1 h2
  have hcomb : r ∣ ((s0 - (alpha - c0 * x0)) -
        (s0' - (alpha - c0' * x0))) * inv + ((c0' - c0) * inv - 1) * x0 :=
    dvd_add (dvd_mul_of_dvd_left hA inv) (dvd_mul_of_dvd_left hinv x0)
  have heq : ((s0 - (alpha - c0 * x0)) -
        (s0' - (alpha - c0' * x0))) * inv + ((c0' - c0) * inv - 1) * x0 =
      -(x0 - (s0 - s0') * inv) := by ring
  rw [heq] at hcomb
  exact dvd_neg.mp hcomb

/-- Extraction in congruence form: the recovered response expression
`(s0 - s0') * inv` satisfies `(s0 - s0') * inv ≡ x0 (mod r)`. -/
theorem H3_recovered_key_modEq (r c0 c0' s0 s0' alpha x0 inv : ℤ)
    (h1 : r ∣ (s0 - (alpha - c0 * x0)))
    (h2 : r ∣ (s0' - (alpha - c0' * x0)))
    (hinv : r ∣ ((c0' - c0) * inv - 1)) :
    (s0 - s0') * inv ≡ x0 [ZMOD r] := by
  rw [Int.modEq_iff_dvd]
  exact H3 r c0 c0' s0 s0' alpha x0 inv h1 h2 hinv

/-- Nonce-reuse consistency: if both transcripts share the same nonce
`alpha`, subtracting their ring-closure equations gives
`r | ((s0 - s0') - (c0' - c0) * x0)`, which is the challenge-response factor
driving the extraction. -/
theorem H3_challenge_response_difference (r c0 c0' s0 s0' alpha x0 : ℤ)
    (h1 : r ∣ (s0 - (alpha - c0 * x0)))
    (h2 : r ∣ (s0' - (alpha - c0' * x0))) :
    r ∣ ((s0 - s0') - (c0' - c0) * x0) := by
  have hA : r ∣ (s0 - (alpha - c0 * x0)) - (s0' - (alpha - c0' * x0)) :=
    dvd_sub h1 h2
  have heq : (s0 - (alpha - c0 * x0)) - (s0' - (alpha - c0' * x0)) =
      (s0 - s0') - (c0' - c0) * x0 := by ring
  rwa [heq] at hA

end ECDLP.R364
