import Mathlib.Tactic

namespace ECDLP.R354J0

/-- A 2-cycle of elliptic curves over prime fields with Frobenius traces `tp`, `tq`:
`#E_p(F_p) = p + 1 - tp = q` and `#E_q(F_q) = q + 1 - tq = p`. -/
def IsTwoCycle (p q tp tq : ℤ) : Prop :=
  p + 1 - tp = q ∧ q + 1 - tq = p

/-- `ECDLP.R354J0.H2`: on a 2-cycle of ordinary `j = 0` curves over fields
with `p, q ≡ 1 mod 3`, the CM norm equations `4p = tp^2 + 3 up^2` and
`4q = tq^2 + 3 uq^2` force the exact conservation law `up^2 = uq^2`. -/
theorem H2 (p q tp tq up uq : ℤ)
    (hc : IsTwoCycle p q tp tq)
    (hp : 4 * p = tp ^ 2 + 3 * up ^ 2)
    (hq : 4 * q = tq ^ 2 + 3 * uq ^ 2) :
    up ^ 2 = uq ^ 2 := by
  rcases hc with ⟨hpq, hqp⟩
  have ht : tq = 2 - tp := by linarith
  subst ht
  nlinarith [hp, hq, hpq, hqp]

end ECDLP.R354J0
