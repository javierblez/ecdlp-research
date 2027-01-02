import Mathlib.Tactic

namespace ECDLP
namespace R1033

/-! # R1033 Step 3: Chudnovsky-Jacobian field-work conservation (`ECDLP.R1033.H3`)

Family and model parameters (evidence status: conditional algebraic
work-conservation theorem, proved in the Lean 4 kernel):
* Prime-order $j=0$ CM curve $E_b/\mathbb{F}_p : y^2=x^3+b$ ($a=0$,
  $b\in\mathbb{F}_p^*$) over pseudo-Mersenne $p=2^k-c\equiv1\pmod3$, prime
  order $r>3$, cofactor $h=1$, $G_6=\langle-1,\phi\rangle$.
* $G_6$-quotient group-step work satisfies `6 * c * W_step ^ 2 >= r - 1`.
* Each group step (Chudnovsky-Jacobian doubling/addition; the `a=0` doubling
  formulas have constant field-operation count) costs
  `C_chud >= 1` field multiplications/squarings, with total field-operation
  work `W_field >= C_chud * W_step`.

`H3` proves `6*c*W_field^2 >= C_chud^2*(r-1)` and
`6*c*W_field^2 >= r-1`, conserving the $G_6$-quotient work floor in field
operations and ruling out an $o(\sqrt r)$ improvement from Chudnovsky
coordinate arithmetic alone.
-/

/-- `ECDLP.R1033.H3`: Chudnovsky-Jacobian field-work conservation. -/
theorem H3 (r c W_step C_chud W_field : Nat)
    (h_base : 6 * c * W_step ^ 2 >= r - 1)
    (hC : C_chud >= 1)
    (h_field : W_field >= C_chud * W_step) :
    6 * c * W_field ^ 2 >= C_chud ^ 2 * (r - 1) ∧
      6 * c * W_field ^ 2 >= r - 1 := by
  have hprod_sq : (C_chud * W_step) ^ 2 <= W_field ^ 2 :=
    Nat.pow_le_pow_left h_field 2
  have hmul_step : 6 * c * (C_chud * W_step) ^ 2 <=
      6 * c * W_field ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hprod_sq
  -- First conclusion: multiply the group-step base bound by C_chud^2.
  have hCbase : C_chud ^ 2 * (r - 1) <=
      C_chud ^ 2 * (6 * c * W_step ^ 2) :=
    Nat.mul_le_mul_left (C_chud ^ 2) h_base
  have hterm : C_chud ^ 2 * (6 * c * W_step ^ 2) <=
      6 * c * W_field ^ 2 := by
    have hEq : C_chud ^ 2 * (6 * c * W_step ^ 2) =
        6 * c * (C_chud * W_step) ^ 2 := by ring
    rw [hEq]
    exact hmul_step
  have hfirst : 6 * c * W_field ^ 2 >= C_chud ^ 2 * (r - 1) :=
    le_trans hCbase hterm
  -- Second conclusion: C_chud >= 1 gives r-1 <= C_chud^2*(r-1).
  have hCsq : 1 <= C_chud ^ 2 := by
    have h := Nat.pow_le_pow_left hC 2
    simpa using h
  have h1mul : 1 * (r - 1) <= C_chud ^ 2 * (r - 1) :=
    Nat.mul_le_mul_right (r - 1) hCsq
  have hsecond : 6 * c * W_field ^ 2 >= r - 1 :=
    le_trans (by simpa using h1mul) hfirst
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `H3`. -/
theorem main (r c W_step C_chud W_field : Nat)
    (h_base : 6 * c * W_step ^ 2 >= r - 1)
    (hC : C_chud >= 1)
    (h_field : W_field >= C_chud * W_step) :
    6 * c * W_field ^ 2 >= C_chud ^ 2 * (r - 1) ∧
      6 * c * W_field ^ 2 >= r - 1 :=
  H3 r c W_step C_chud W_field h_base hC h_field

end R1033
end ECDLP
