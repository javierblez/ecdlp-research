import Mathlib.Tactic

namespace ECDLP.R354J0

/-- A 2-cycle of elliptic curves over prime fields with Frobenius traces `tp`, `tq`:
`#E_p(F_p) = p + 1 - tp = q` and `#E_q(F_q) = q + 1 - tq = p`. -/
def IsTwoCycle (p q tp tq : ℤ) : Prop :=
  p + 1 - tp = q ∧ q + 1 - tq = p

/-- `ECDLP.R354J0.H1`: an amicable 2-cycle of elliptic curves forces the Frobenius
traces to sum to `2`, i.e. `t_p + t_q = 2`. -/
theorem H1 (p q tp tq : ℤ) (hp : p + 1 - tp = q)
    (hq : q + 1 - tq = p) : tp + tq = 2 := by
  linarith

/-- Equivalent packaged form using `IsTwoCycle`. -/
theorem trace_sum_of_twoCycle (p q tp tq : ℤ) (h : IsTwoCycle p q tp tq) :
    tp + tq = 2 := by
  rcases h with ⟨hp, hq⟩
  exact H1 p q tp tq hp hq

end ECDLP.R354J0
