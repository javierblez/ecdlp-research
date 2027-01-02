import Mathlib.Tactic

namespace ECDLP
namespace R1031

/-! # R1031 Step 2: $G_6$-quotient point-decompression work conservation (`ECDLP.R1031.H2`)

Family setting (exact, evidence status: verified algebraic statement over the
compressed $G_6$-orbit model):
* $E_b / \mathbb{F}_p : y^2 = x^3 + b$ ($a = 0$, $b \in \mathbb{F}_p^*$), with
  pseudo-Mersenne $p = 2^k - c \equiv 1 \pmod 3$, prime order
  $r = \#E_b(\mathbb{F}_p) > 3$, and cofactor $h = 1$.
* $G_6 = \langle -1, \phi \rangle$ where $\phi(x, y) = (\beta x, y)$ and
  $\beta^2 + \beta + 1 \equiv 0 \pmod p$.
* By H1, the $G_6$-orbit is uniquely compressed to the scalar $u = y^2 \in \mathbb{F}_p$.

Computational model (explicit):
* Generic $G_6$-quotient orbit queries against the orbit-sized search space,
  whose generic baseline satisfies the calibrated order-6 automorphism
  Pollard-rho lower bound
  `r - 1 <= 6 * c * W_base ^ 2` for a constant `c = c_G6` and baseline total
  work `W_base` (corresponding to the sqrt(6) equivalence-class reduction).
* Decompressing a queried compressed orbit scalar `u = y^2` back to a curve
  point `(x, y)` requires a square root `y = ±sqrt(u)` and a cube root
  `x = beta^i * cbrt(u - b)` in `F_p`; this step costs `C_lift >= 1` field
  operations.
* The compressed-orbit solver's total work satisfies
  `W_lift >= C_lift * W_base`.

Under these hypotheses `H2` proves
  `C_lift ^ 2 * (r - 1) <= 6 * c * W_lift ^ 2` and
  `r - 1 <= 6 * c * W_lift ^ 2`,
so `W_lift` remains `Omega(sqrt(r / (6 c)))`: single-scalar `u = y^2`
compression enables no `o(sqrt(r))` asymptotic speedup over the calibrated
`sqrt(6)` order-6 automorphism Pollard-rho baseline.
-/

/-- Auxiliary work-conservation inequality for `H2`. -/
lemma H2_aux (r c W_base C_lift W_lift : Nat)
    (h_base : r - 1 <= 6 * c * W_base ^ 2)
    (hC : 1 <= C_lift)
    (h_lift : C_lift * W_base <= W_lift) :
    C_lift ^ 2 * (r - 1) <= 6 * c * W_lift ^ 2 ∧
      r - 1 <= 6 * c * W_lift ^ 2 := by
  -- C_lift >= 1 implies W_base <= C_lift * W_base <= W_lift.
  have hWm : W_base * 1 <= W_base * C_lift :=
    Nat.mul_le_mul_left W_base (by simpa using hC)
  have hW : W_base <= C_lift * W_base := by
    calc
      W_base = W_base * 1 := by ring
      _ <= W_base * C_lift := hWm
      _ = C_lift * W_base := by ring
  have hW_le : W_base <= W_lift := le_trans hW h_lift
  have hW_sq_le : W_base ^ 2 <= W_lift ^ 2 :=
    Nat.pow_le_pow_left hW_le 2
  have h_base_lift : 6 * c * W_base ^ 2 <= 6 * c * W_lift ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hW_sq_le
  -- Squared lift-cost work transfer.
  have hmul : C_lift ^ 2 * (r - 1) <= C_lift ^ 2 * (6 * c * W_base ^ 2) :=
    Nat.mul_le_mul_left (C_lift ^ 2) h_base
  have hprod_sq : (C_lift * W_base) ^ 2 <= W_lift ^ 2 :=
    Nat.pow_le_pow_left h_lift 2
  have hterm : C_lift ^ 2 * (6 * c * W_base ^ 2) <= 6 * c * W_lift ^ 2 := by
    have hEq : C_lift ^ 2 * (6 * c * W_base ^ 2) =
        (6 * c) * ((C_lift * W_base) ^ 2) := by ring
    rw [hEq]
    exact Nat.mul_le_mul_left (6 * c) hprod_sq
  exact ⟨le_trans hmul hterm, le_trans h_base h_base_lift⟩

/-- `ECDLP.R1031.H2`: $G_6$-quotient point-decompression work conservation. -/
theorem H2 (r c W_base C_lift W_lift : Nat)
    (h_base : r - 1 <= 6 * c * W_base ^ 2)
    (hC : 1 <= C_lift)
    (h_lift : C_lift * W_base <= W_lift) :
    C_lift ^ 2 * (r - 1) <= 6 * c * W_lift ^ 2 ∧
      r - 1 <= 6 * c * W_lift ^ 2 :=
  H2_aux r c W_base C_lift W_lift h_base hC h_lift

/-- Includes the consequence that any solver work `W_lift` satisfying the
hypotheses cannot violate the baseline squared bound `r - 1 <= 6 c W_lift^2`. -/
theorem H2_no_speedup (r c W_base C_lift W_lift : Nat)
    (h_base : r - 1 <= 6 * c * W_base ^ 2)
    (hC : 1 <= C_lift)
    (h_lift : C_lift * W_base <= W_lift)
    (h_fast : 6 * c * W_lift ^ 2 < r - 1) : False := by
  have h := (H2 r c W_base C_lift W_lift h_base hC h_lift).2
  exact (not_lt_of_ge h) h_fast

/-- `main` alias for `H2`. -/
theorem main (r c W_base C_lift W_lift : Nat)
    (h_base : r - 1 <= 6 * c * W_base ^ 2)
    (hC : 1 <= C_lift)
    (h_lift : C_lift * W_base <= W_lift) :
    C_lift ^ 2 * (r - 1) <= 6 * c * W_lift ^ 2 ∧
      r - 1 <= 6 * c * W_lift ^ 2 :=
  H2 r c W_base C_lift W_lift h_base hC h_lift

end R1031
end ECDLP
