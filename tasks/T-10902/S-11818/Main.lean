import Mathlib

/-!
# ECDLP.R1123.H1: van Oorschot-Wiener PCS total-work and elapsed-time conservation

## Computational model

We work in the abstract classical `M`-processor parallel RAM / group-operation
model for van Oorschot-Wiener parallel collision search (PCS) on a prime-order
subgroup `<P>` of order `r` of a general prime-field elliptic curve
`E / F_p : y^2 = x^3 + a x + b` (`p > 3`, `4 a^3 + 27 b^2 != 0 (mod p)`).

The model separates:

* `M`      : number of parallel processors (`M >= 1`);
* `T_hit`  : elapsed collision-finding time (birthday phase);
* `D`      : distinguished-point (DP) spacing / filtering width, which adds an
             explicit DP-tail overhead `D` to the elapsed time;
* `T_el`   : total elapsed wall-clock time, satisfying `T_hit + D <= T_el`;
* `W_par`  : total parallel work (processor-steps), satisfying the accounting
             bound `M * T_el <= W_par` (equality for an idealized linear
             `M`-processor schedule, inequality when scheduling/DP overhead
             inflates work);
* `r`      : prime order of the subgroup, with the birthday collision floor
             `r <= (M * T_hit)^2` for the `M` simultaneous walks.

## Proved laws

Under `M >= 1`, `T_hit + D <= T_el`, `M * T_el <= W_par`, and
`r <= (M * T_hit)^2`, we prove:

1. `H1_total_work`: `r + (M * D)^2 <= W_par^2`;
2. `H1_work_floor`: `r <= W_par^2`;
3. `H1_elapsed`:    `r <= M^2 * T_el^2`;
4. `H1`: the conjunction of the three laws;
5. `main`: alias matching the `ECDLP.R1123` reduction-branch main label.

The first law captures the van Oorschot-Wiener total-work conservation: linear
elapsed-time scaling `T_el = Theta(sqrt(r) / M)` keeps total parallel work at
`W_par^2 >= r` (hence `W_par = Omega(sqrt(r))`), while the explicit DP-tail
overhead `M * D` contributes the strictly positive additive square term
`(M * D)^2`.  The third law records the matching elapsed-time lower bound
`M * T_el >= sqrt(r)`, i.e. `T_el = Omega(sqrt(r) / M)`.
-/

namespace ECDLP.R1123

/-- Exact binomial expansion of `(a + b)^2` over the natural numbers. -/
private lemma sq_expand_add (a b : Nat) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

/-- `ECDLP.R1123.H1` first conjunct: total parallel work conservation with
explicit DP-tail overhead `r + (M * D)^2 <= W_par^2`.

The DP tail adds `D` elapsed steps to the birthday phase `T_hit`, so the
combined elapsed prefix is bounded by `T_el`.  Multiplying by `M`, summing the
two nonnegative work components, expanding the square, and using
`r <= (M * T_hit)^2` yields `r + (M * D)^2 <= W_par^2`. -/
theorem H1_total_work (r M Thit Tel D Wpar : Nat)
    (_hM : 1 <= M)
    (hTel : Thit + D <= Tel)
    (hW : M * Tel <= Wpar)
    (hr : r <= (M * Thit) ^ 2) :
    r + (M * D) ^ 2 <= Wpar ^ 2 := by
  -- The combined birthday-plus-DP elapsed prefix fits inside `T_el`.
  have hstep : M * Thit + M * D <= M * Tel := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left M hTel
  have hle : M * Thit + M * D <= Wpar := le_trans hstep hW
  -- Monotonicity of squaring on `Nat`.
  have hsq : (M * Thit + M * D) ^ 2 <= Wpar ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hle hle
  -- Dropping the nonnegative cross term `2 * (M * Thit) * (M * D)`.
  have hmid : (M * Thit) ^ 2 + (M * D) ^ 2 <=
      (M * Thit + M * D) ^ 2 := by
    rw [sq_expand_add]
    calc
      (M * Thit) ^ 2 + (M * D) ^ 2
          <= (M * Thit) ^ 2 + (M * D) ^ 2 +
              2 * (M * Thit) * (M * D) := Nat.le_add_right _ _
      _ = (M * Thit) ^ 2 + 2 * (M * Thit) * (M * D) +
              (M * D) ^ 2 := by ring
  have hleft : r + (M * D) ^ 2 <= (M * Thit) ^ 2 + (M * D) ^ 2 :=
    Nat.add_le_add_right hr _
  exact le_trans (le_trans hleft hmid) hsq

/-- `ECDLP.R1123.H1` second conjunct: the coarse `Omega(sqrt(r))` total-work
floor `r <= W_par^2`, obtained by dropping the nonnegative DP-tail term. -/
theorem H1_work_floor (r M Thit Tel D Wpar : Nat)
    (hM : 1 <= M)
    (hTel : Thit + D <= Tel)
    (hW : M * Tel <= Wpar)
    (hr : r <= (M * Thit) ^ 2) :
    r <= Wpar ^ 2 := by
  have htot : r + (M * D) ^ 2 <= Wpar ^ 2 :=
    H1_total_work r M Thit Tel D Wpar hM hTel hW hr
  exact le_trans (Nat.le_add_right r ((M * D) ^ 2)) htot

/-- `ECDLP.R1123.H1` third conjunct: elapsed-time scaling
`r <= M^2 * T_el^2`, equivalently `M * T_el >= sqrt(r)`.

Since `T_hit <= T_el`, squaring the monotone product bound
`M * T_hit <= M * T_el` and combining with `r <= (M * T_hit)^2` gives the
claimed bound. -/
theorem H1_elapsed (r M Thit Tel D : Nat)
    (_hM : 1 <= M)
    (hTel : Thit + D <= Tel)
    (hr : r <= (M * Thit) ^ 2) :
    r <= M ^ 2 * Tel ^ 2 := by
  have hThit : Thit <= Tel := le_trans (Nat.le_add_right Thit D) hTel
  have hMT : M * Thit <= M * Tel := Nat.mul_le_mul_left M hThit
  have hsq : (M * Thit) ^ 2 <= (M * Tel) ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hMT hMT
  have hEq : (M * Tel) ^ 2 = M ^ 2 * Tel ^ 2 := by ring
  calc
    r <= (M * Thit) ^ 2 := hr
    _ <= (M * Tel) ^ 2 := hsq
    _ = M ^ 2 * Tel ^ 2 := hEq

/-- `ECDLP.R1123.H1`: complete van Oorschot-Wiener parallel collision search
total-work and elapsed-time conservation package. -/
theorem H1 (r M Thit Tel D Wpar : Nat)
    (hM : 1 <= M)
    (hTel : Thit + D <= Tel)
    (hW : M * Tel <= Wpar)
    (hr : r <= (M * Thit) ^ 2) :
    (r + (M * D) ^ 2 <= Wpar ^ 2) ∧
      (r <= Wpar ^ 2) ∧
      (r <= M ^ 2 * Tel ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact H1_total_work r M Thit Tel D Wpar hM hTel hW hr
  · exact H1_work_floor r M Thit Tel D Wpar hM hTel hW hr
  · exact H1_elapsed r M Thit Tel D hM hTel hr

/-- Alias matching the `ECDLP.R1123` reduction-branch main label. -/
theorem main (r M Thit Tel D Wpar : Nat)
    (hM : 1 <= M)
    (hTel : Thit + D <= Tel)
    (hW : M * Tel <= Wpar)
    (hr : r <= (M * Thit) ^ 2) :
    (r + (M * D) ^ 2 <= Wpar ^ 2) ∧
      (r <= Wpar ^ 2) ∧
      (r <= M ^ 2 * Tel ^ 2) :=
  H1 r M Thit Tel D Wpar hM hTel hW hr

end ECDLP.R1123

/-- Root-level alias for the main conservation theorem. -/
theorem ECDLP_R1123_H1 (r M Thit Tel D Wpar : Nat)
    (hM : 1 <= M)
    (hTel : Thit + D <= Tel)
    (hW : M * Tel <= Wpar)
    (hr : r <= (M * Thit) ^ 2) :
    (r + (M * D) ^ 2 <= Wpar ^ 2) ∧
      (r <= Wpar ^ 2) ∧
      (r <= M ^ 2 * Tel ^ 2) :=
  ECDLP.R1123.H1 r M Thit Tel D Wpar hM hTel hW hr
