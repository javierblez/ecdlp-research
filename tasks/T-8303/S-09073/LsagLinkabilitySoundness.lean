import Mathlib.Tactic

/-!
# T-8303 companion: LSAG key-image linkability soundness

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R364`
proving `ECDLP.R364.H2`: two accepting LSAG transcripts `(c0, s0)` and
`(c0', s0')` sharing commitments `(L0, R0)` and a claimed key image
`I' = [g] G = [g - x0*h] G + [x0] H` (with `P0 = [x0]G`, `H = [h]G`, and
ring-closure equations on both `G` and `H` rings) satisfy
`r | (c0 - c0') * (g - x0*h)`.  Hence if `r` is prime and the challenges
differ modulo `r`, then `r | (g - x0*h)`, so the forged key image must equal
the honest key image `[x0] H`.
-/

namespace ECDLP.R364

/-- **T-8303 target theorem `ECDLP.R364.H2`**: key-image linkability soundness.
The two commitments `L0` (G-ring response equation) and `R0` (key-image
H-ring response equation) are shared by accepting transcripts `(c0,s0)` and
`(c0',s0')`; eliminating the shared nonce differences gives
`r | (c0 - c0') * (g - x0*h)`. -/
theorem H2 (r c0 c0' s0 s0' x0 g h : ℤ)
    (hL : r ∣ (s0 + c0 * x0) - (s0' + c0' * x0))
    (hR : r ∣ (s0 * h + c0 * g) - (s0' * h + c0' * g)) :
    r ∣ (c0 - c0') * (g - x0 * h) := by
  have hcomb : r ∣ ((s0 * h + c0 * g) - (s0' * h + c0' * g)) -
      ((s0 + c0 * x0) - (s0' + c0' * x0)) * h :=
    dvd_sub hR (dvd_mul_of_dvd_left hL h)
  have heq : ((s0 * h + c0 * g) - (s0' * h + c0' * g)) -
      ((s0 + c0 * x0) - (s0' + c0' * x0)) * h =
      (c0 - c0') * (g - x0 * h) := by ring
  rwa [heq] at hcomb

end ECDLP.R364
