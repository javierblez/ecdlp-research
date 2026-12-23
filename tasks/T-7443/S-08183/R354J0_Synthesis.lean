import Mathlib.Tactic

namespace ECDLP.R354J0

/-- A 2-cycle of elliptic curves over prime fields with Frobenius traces `tp`, `tq`:
`#E_p(F_p) = p + 1 - tp = q` and `#E_q(F_q) = q + 1 - tq = p`. -/
def IsTwoCycle (p q tp tq : ℤ) : Prop :=
  p + 1 - tp = q ∧ q + 1 - tq = p

/-- Trace-sum identity for a 2-cycle: `tp + tq = 2`. -/
theorem H1 (p q tp tq : ℤ) (hp : p + 1 - tp = q)
    (hq : q + 1 - tq = p) : tp + tq = 2 := by
  linarith

/-- CM imaginary-part conservation for `j = 0` 2-cycles: the two norm
equations `4p = tp^2 + 3up^2` and `4q = tq^2 + 3uq^2` force `up^2 = uq^2`. -/
theorem H2 (p q tp tq up uq : ℤ)
    (hc : IsTwoCycle p q tp tq)
    (hp : 4 * p = tp ^ 2 + 3 * up ^ 2)
    (hq : 4 * q = tq ^ 2 + 3 * uq ^ 2) :
    up ^ 2 = uq ^ 2 := by
  rcases hc with ⟨hpq, hqp⟩
  have ht : tq = 2 - tp := by linarith
  subst ht
  nlinarith [hp, hq, hpq, hqp]

/-- `ECDLP.R354J0.H3`: synthesis of the 2-cycle trace identity, the exact
CM imaginary-part conservation law, non-anomalous separation `p = q ↔ tp = 1`,
and the combined invariant `2(p+q) = (tp - 1)^2 + 1 + 3up^2`. -/
theorem H3 (p q tp tq up uq : ℤ)
    (hc : IsTwoCycle p q tp tq)
    (hp : 4 * p = tp ^ 2 + 3 * up ^ 2)
    (hq : 4 * q = tq ^ 2 + 3 * uq ^ 2) :
    tp + tq = 2 ∧
    up ^ 2 = uq ^ 2 ∧
    (p = q ↔ tp = 1) ∧
    2 * (p + q) = (tp - 1) ^ 2 + 1 + 3 * up ^ 2 := by
  rcases hc with ⟨hpq, hqp⟩
  have hsum : tp + tq = 2 := by linarith
  have ht : tq = 2 - tp := by linarith
  have hcons : up ^ 2 = uq ^ 2 := by
    subst ht
    nlinarith [hp, hq, hpq, hqp]
  have hsep : p = q ↔ tp = 1 := by
    constructor
    · intro hpq_eq
      linarith
    · intro htp
      linarith
  have hinv : 2 * (p + q) = (tp - 1) ^ 2 + 1 + 3 * up ^ 2 := by
    subst ht
    nlinarith [hp, hq, hpq, hqp]
  exact ⟨hsum, hcons, hsep, hinv⟩

/-- `ECDLP.R354J0.main`: packaged synthesis of all claimed 2-cycle
identities from `H3`. -/
theorem main (p q tp tq up uq : ℤ)
    (hc : IsTwoCycle p q tp tq)
    (hp : 4 * p = tp ^ 2 + 3 * up ^ 2)
    (hq : 4 * q = tq ^ 2 + 3 * uq ^ 2) :
    (tp + tq = 2 ∧
      up ^ 2 = uq ^ 2 ∧
      (p = q ↔ tp = 1) ∧
      2 * (p + q) = (tp - 1) ^ 2 + 1 + 3 * up ^ 2) := by
  exact H3 p q tp tq up uq hc hp hq

end ECDLP.R354J0
