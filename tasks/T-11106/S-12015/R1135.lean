import Mathlib.Tactic

namespace ECDLP
namespace R1135

/-! # R1135 Step 1: RSR blinding and amplification work conservation (`ECDLP.R1135.H1`)

General prime-field setting (model assumptions, evidence status: proved
algebraic/work-conservation implication):
* $E/\mathbb{F}_p : y^2=x^3+ax+b$ ($p>3$, $4a^3+27b^2\not\equiv0\pmod p$)
  with prime-order subgroup $\langle P\rangle$ of order $r$.
* An average-case ECDLP solver of cost $C_{\mathrm{avg}}\ge1$ succeeds on an
  $e_{\mathrm{num}}/e_{\mathrm{den}}$ fraction ($1\le e_{\mathrm{num}}\le
  e_{\mathrm{den}}$) of uniform targets.
* $K$ independent multiplicative-additive blindings
  $Q'=[u]Q+[v]P$ with $K e_{\mathrm{num}}\ge e_{\mathrm{den}}$, per-call
  blinding cost $C_{\mathrm{blind}}\ge1$,
  $W_{\mathrm{call}}\ge C_{\mathrm{blind}}+C_{\mathrm{avg}}$, and
  $W_{\mathrm{wc}}\ge K W_{\mathrm{call}}$.

`H1` proves `e_num * W_wc >= e_den * (C_blind + C_avg)` and
`e_num^2 * W_wc^2 >= e_den^2 * C_avg^2`.
-/

/-- `ECDLP.R1135.H1`: RSR blinding/amplification work conservation. -/
theorem H1 (e_num e_den K C_blind C_avg W_call W_wc : Nat)
    (_hnum : 1 <= e_num)
    (_hle : e_num <= e_den)
    (hK : K * e_num >= e_den)
    (_hCb : C_blind >= 1)
    (_hCavg : C_avg >= 1)
    (h_call : W_call >= C_blind + C_avg)
    (h_wc : W_wc >= K * W_call) :
    e_num * W_wc >= e_den * (C_blind + C_avg) ∧
      e_num ^ 2 * W_wc ^ 2 >= e_den ^ 2 * C_avg ^ 2 := by
  -- First conclusion.
  have hcall_sum : C_blind + C_avg <= W_call := h_call
  have hKmult : K * (C_blind + C_avg) <= K * W_call :=
    Nat.mul_le_mul_left K hcall_sum
  have hKwc : K * (C_blind + C_avg) <= W_wc := le_trans hKmult h_wc
  have hmul_e : e_num * (K * (C_blind + C_avg)) <= e_num * W_wc :=
    Nat.mul_le_mul_left e_num hKwc
  have hcomm : e_num * (K * (C_blind + C_avg)) =
      (K * e_num) * (C_blind + C_avg) := by ring
  have hKden : e_den * (C_blind + C_avg) <=
      (K * e_num) * (C_blind + C_avg) :=
    Nat.mul_le_mul_right (C_blind + C_avg) hK
  have hfirst' : e_den * (C_blind + C_avg) <= e_num * W_wc := by
    calc
      e_den * (C_blind + C_avg)
          <= (K * e_num) * (C_blind + C_avg) := hKden
      _ = e_num * (K * (C_blind + C_avg)) := by rw [hcomm]
      _ <= e_num * W_wc := hmul_e
  -- Second conclusion: C_blind + C_avg >= C_avg, then square the linear bound.
  have hCsum : C_avg <= C_blind + C_avg := Nat.le_add_left C_avg C_blind
  have hlin_avg : e_den * C_avg <= e_num * W_wc := by
    have h := Nat.mul_le_mul_left e_den hCsum
    exact le_trans h hfirst'
  have hsq : (e_den * C_avg) ^ 2 <= (e_num * W_wc) ^ 2 :=
    Nat.pow_le_pow_left hlin_avg 2
  have hsqL : (e_den * C_avg) ^ 2 = e_den ^ 2 * C_avg ^ 2 := by ring
  have hsqR : (e_num * W_wc) ^ 2 = e_num ^ 2 * W_wc ^ 2 := by ring
  rw [hsqL, hsqR] at hsq
  exact ⟨hfirst', hsq⟩

/-- `main` alias for `H1`. -/
theorem main (e_num e_den K C_blind C_avg W_call W_wc : Nat)
    (hnum : 1 <= e_num)
    (hle : e_num <= e_den)
    (hK : K * e_num >= e_den)
    (hCb : C_blind >= 1)
    (hCavg : C_avg >= 1)
    (h_call : W_call >= C_blind + C_avg)
    (h_wc : W_wc >= K * W_call) :
    e_num * W_wc >= e_den * (C_blind + C_avg) ∧
      e_num ^ 2 * W_wc ^ 2 >= e_den ^ 2 * C_avg ^ 2 :=
  H1 e_num e_den K C_blind C_avg W_call W_wc
    hnum hle hK hCb hCavg h_call h_wc

end R1135
end ECDLP
