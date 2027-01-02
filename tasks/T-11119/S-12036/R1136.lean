import Mathlib.Tactic

namespace ECDLP
namespace R1136

/-!
# R1136 Step 1: Lange-Winterhof interpolation degree-support conservation
(`ECDLP.R1136.H1`)

## Input class and algebraic-interpolation model

Input class: a general prime-field elliptic curve
`E / F_p : y^2 = x^3 + a*x + b`, with `p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`, and a prime-order subgroup `<P>` of order `r`.
For targets `Q = [n]P`, an interpolation table represents the discrete log
`n = log_P(Q)` by a polynomial `f` of degree `d` in an algebraic coordinate
(e.g. a coordinate derived from `P + [j]P` or a shift coordinate).

Model assumptions recorded for this step:
* `s` is the number of supported interpolation points;
* degree-support bound: `c_deg * d >= s` with `c_deg >= 1`;
* construction/evaluation work: `W_interp >= d`;
* coefficient storage: `M_poly >= d`.

Evidence labels: the three conservation conclusions are **proved** algebraic
implications (Lean 4, zero `sorry`, zero custom axioms) conditional on the
stated degree/work/storage model hypotheses; they do not assert that a
particular curve admits a nontrivial low-degree interpolating table.

`ECDLP.R1136.H1` plugs into `ECDLP.R1136.main` as the degree-support and
memory/work conservation component; Step 2 combines `c_deg * W_interp >= s`
with `K * s >= r` and AM-GM, and Step 3 specializes `1 <= c_deg <= 2`.
-/

/-- `ECDLP.R1136.H1`: interpolation degree-support, work, storage, and product
conservation. -/
theorem H1 (s d c_deg W_interp M_poly : Nat)
    (h_cdeg : 1 <= c_deg)
    (h_deg : c_deg * d >= s)
    (h_work : W_interp >= d)
    (h_mem : M_poly >= d) :
    c_deg * W_interp >= s ∧
      c_deg * M_poly >= s ∧
      c_deg ^ 2 * (W_interp * M_poly) >= s ^ 2 := by
  have _ := h_cdeg
  have hW : c_deg * W_interp >= c_deg * d :=
    Nat.mul_le_mul_left c_deg h_work
  have hM : c_deg * M_poly >= c_deg * d :=
    Nat.mul_le_mul_left c_deg h_mem
  have hfirst : c_deg * W_interp >= s := le_trans h_deg hW
  have hsecond : c_deg * M_poly >= s := le_trans h_deg hM
  have hprod : (c_deg * W_interp) * (c_deg * M_poly) >= s * s :=
    Nat.mul_le_mul hfirst hsecond
  have hsq : c_deg ^ 2 * (W_interp * M_poly) =
      (c_deg * W_interp) * (c_deg * M_poly) := by ring
  have hthird : c_deg ^ 2 * (W_interp * M_poly) >= s ^ 2 := by
    rw [hsq, pow_two]
    exact hprod
  exact ⟨hfirst, hsecond, hthird⟩

/-- `main` alias for `ECDLP.R1136.H1`. -/
theorem main (s d c_deg W_interp M_poly : Nat)
    (h_cdeg : 1 <= c_deg)
    (h_deg : c_deg * d >= s)
    (h_work : W_interp >= d)
    (h_mem : M_poly >= d) :
    c_deg * W_interp >= s ∧
      c_deg * M_poly >= s ∧
      c_deg ^ 2 * (W_interp * M_poly) >= s ^ 2 :=
  H1 s d c_deg W_interp M_poly h_cdeg h_deg h_work h_mem

end R1136
end ECDLP
