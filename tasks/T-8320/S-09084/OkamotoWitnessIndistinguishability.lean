import Mathlib.Tactic

/-!
# T-8320 companion: Okamoto witness-indistinguishability and distinct-representation-to-ECDLP reduction

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R365`
proving `ECDLP.R365.H3`: witness-indistinguishability
`(x1 - delta*alpha) + alpha*(x2 + delta) = x1 + alpha*x2`, and exact ECDLP
recovery `r | (alpha - (x1 - x1') * inv)` from any two representations
`(x1,x2)`, `(x1',x2')` of the same `Y` with `(x2' - x2) * inv ≡ 1 (mod r)`.
-/

namespace ECDLP.R365

/-- Witness-indistinguishability: for any shift `delta`, re-randomizing a
valid representation `(x1, x2)` of `Y = [x1]G + [x2]H` (with `H = [alpha]G`)
gives another valid representation `(x1 - delta*alpha, x2 + delta)` of the
same scalar `x1 + alpha*x2`. -/
theorem witness_indistinguishable (x1 x2 alpha delta : ℤ) :
    (x1 - delta * alpha) + alpha * (x2 + delta) = x1 + alpha * x2 := by
  ring

/-- **T-8320 target theorem `ECDLP.R365.H3`**: witness-indistinguishability and
exact extraction of `alpha = log_G(H)` from two distinct representations of
`Y` using `(x2' - x2) * inv ≡ 1 (mod r)`. -/
theorem H3 (r x1 x2 x1' x2' alpha inv delta : ℤ)
    (hrep : r ∣ ((x1 + alpha * x2) - (x1' + alpha * x2')))
    (hinv : r ∣ ((x2' - x2) * inv - 1)) :
    (x1 - delta * alpha) + alpha * (x2 + delta) = x1 + alpha * x2 ∧
    r ∣ (alpha - (x1 - x1') * inv) := by
  constructor
  · ring
  · have hcomb : r ∣ ((x1 + alpha * x2) - (x1' + alpha * x2')) * inv +
        ((x2' - x2) * inv - 1) * alpha :=
      dvd_add (dvd_mul_of_dvd_left hrep inv) (dvd_mul_of_dvd_left hinv alpha)
    have heq : ((x1 + alpha * x2) - (x1' + alpha * x2')) * inv +
        ((x2' - x2) * inv - 1) * alpha =
        -(alpha - (x1 - x1') * inv) := by ring
    rw [heq] at hcomb
    exact dvd_neg.mp hcomb

/-- Congruence form of exact ECDLP recovery: `(x1 - x1') * inv ≡ alpha (mod r)`. -/
theorem H3_recovers_alpha_modEq (r x1 x2 x1' x2' alpha inv : ℤ)
    (hrep : r ∣ ((x1 + alpha * x2) - (x1' + alpha * x2')))
    (hinv : r ∣ ((x2' - x2) * inv - 1)) :
    (x1 - x1') * inv ≡ alpha [ZMOD r] := by
  rw [Int.modEq_iff_dvd]
  exact (H3 r x1 x2 x1' x2' alpha inv 0 hrep hinv).2

end ECDLP.R365
