import Mathlib.Tactic

namespace ECDLP
namespace R1031

/-! # R1031 Step 3: $G_6$-quotient compressed-storage bit-complexity conservation (`ECDLP.R1031.H3`)

Family setting (exact, evidence status: verified algebraic statement over the
compressed $G_6$-orbit model):
* $E_b / \mathbb{F}_p : y^2 = x^3 + b$ ($a = 0$, $b \in \mathbb{F}_p^*$), with
  pseudo-Mersenne $p = 2^k - c \equiv 1 \pmod 3$, prime order
  $r = \#E_b(\mathbb{F}_p) > 3$, cofactor $h = 1$, and
  $G_6 = \langle -1, \phi \rangle$, $\phi(x,y) = (\beta x, y)$,
  $\beta^2 + \beta + 1 \equiv 0 \pmod p$.
* By H1/H2, the whole orbit is compressed to $u = y^2 \in \mathbb{F}_p$, and
  decompression costs `C_lift >= 1` field operations with
  `C_lift * W_base <= W_lift` under the calibrated order-6 baseline
  `r - 1 <= 6 * c * W_base ^ 2`.

Compressed-storage bit model (explicit):
* Each compressed orbit scalar `u = y^2` occupies `B_bit >= 1` bits
  (`B_bit = k` when `p = 2^k - c`).
* Bit-level total work obeys `W_bit >= B_bit * W_lift`.

`H3` proves that compressed storage does not evade the work-conservation
floor:
  `(B_bit * C_lift) ^ 2 * (r - 1) <= 6 * c * W_bit ^ 2` and
  `r - 1 <= 6 * c * W_bit ^ 2`.
-/

/-- Auxiliary field-work conservation from the H2 step. -/
lemma H3_lift_aux (r c W_base C_lift W_lift : Nat)
    (h_base : r - 1 <= 6 * c * W_base ^ 2)
    (hC : 1 <= C_lift)
    (h_lift : C_lift * W_base <= W_lift) :
    C_lift ^ 2 * (r - 1) <= 6 * c * W_lift ^ 2 ∧
      r - 1 <= 6 * c * W_lift ^ 2 := by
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

/-- `ECDLP.R1031.H3`: $G_6$-quotient compressed-storage bit-complexity
conservation. -/
theorem H3 (r c W_base C_lift W_lift B_bit W_bit : Nat)
    (h_base : r - 1 <= 6 * c * W_base ^ 2)
    (hC : 1 <= C_lift)
    (h_lift : C_lift * W_base <= W_lift)
    (hB : 1 <= B_bit)
    (h_bit : B_bit * W_lift <= W_bit) :
    (B_bit * C_lift) ^ 2 * (r - 1) <= 6 * c * W_bit ^ 2 ∧
      r - 1 <= 6 * c * W_bit ^ 2 := by
  rcases H3_lift_aux r c W_base C_lift W_lift h_base hC h_lift with ⟨h1, h2⟩
  -- B_bit >= 1 gives W_lift <= B_bit * W_lift <= W_bit.
  have hBm : W_lift * 1 <= W_lift * B_bit :=
    Nat.mul_le_mul_left W_lift (by simpa using hB)
  have hBW : W_lift <= B_bit * W_lift := by
    calc
      W_lift = W_lift * 1 := by ring
      _ <= W_lift * B_bit := hBm
      _ = B_bit * W_lift := by ring
  have hWbit : W_lift <= W_bit := le_trans hBW h_bit
  have hWbit_sq : W_lift ^ 2 <= W_bit ^ 2 :=
    Nat.pow_le_pow_left hWbit 2
  -- First conclusion: transfer squared lift-cost work through B_bit.
  have hA : (B_bit * C_lift) ^ 2 * (r - 1) <=
      B_bit ^ 2 * (6 * c * W_lift ^ 2) := by
    have hEq : (B_bit * C_lift) ^ 2 * (r - 1) =
        B_bit ^ 2 * (C_lift ^ 2 * (r - 1)) := by ring
    rw [hEq]
    exact Nat.mul_le_mul_left (B_bit ^ 2) h1
  have hB : B_bit ^ 2 * (6 * c * W_lift ^ 2) <= 6 * c * W_bit ^ 2 := by
    have hbit_sq : (B_bit * W_lift) ^ 2 <= W_bit ^ 2 :=
      Nat.pow_le_pow_left h_bit 2
    have hEq : B_bit ^ 2 * (6 * c * W_lift ^ 2) =
        6 * c * (B_bit * W_lift) ^ 2 := by ring
    rw [hEq]
    exact Nat.mul_le_mul_left (6 * c) hbit_sq
  have hfirst : (B_bit * C_lift) ^ 2 * (r - 1) <= 6 * c * W_bit ^ 2 :=
    le_trans hA hB
  -- Second conclusion: r - 1 <= 6 c W_lift^2 <= 6 c W_bit^2.
  have hsecond : r - 1 <= 6 * c * W_bit ^ 2 :=
    le_trans h2 (Nat.mul_le_mul_left (6 * c) hWbit_sq)
  exact ⟨hfirst, hsecond⟩

/-- Contrapositive: no bit-work value obeying the H3 hypotheses can beat the
squared baseline floor `6 c W_bit^2 >= r - 1`. -/
theorem H3_no_speedup (r c W_base C_lift W_lift B_bit W_bit : Nat)
    (h_base : r - 1 <= 6 * c * W_base ^ 2)
    (hC : 1 <= C_lift)
    (h_lift : C_lift * W_base <= W_lift)
    (hB : 1 <= B_bit)
    (h_bit : B_bit * W_lift <= W_bit)
    (h_fast : 6 * c * W_bit ^ 2 < r - 1) : False := by
  have h := (H3 r c W_base C_lift W_lift B_bit W_bit
    h_base hC h_lift hB h_bit).2
  exact (not_lt_of_ge h) h_fast

/-- `main` alias for `H3`. -/
theorem main (r c W_base C_lift W_lift B_bit W_bit : Nat)
    (h_base : r - 1 <= 6 * c * W_base ^ 2)
    (hC : 1 <= C_lift)
    (h_lift : C_lift * W_base <= W_lift)
    (hB : 1 <= B_bit)
    (h_bit : B_bit * W_lift <= W_bit) :
    (B_bit * C_lift) ^ 2 * (r - 1) <= 6 * c * W_bit ^ 2 ∧
      r - 1 <= 6 * c * W_bit ^ 2 :=
  H3 r c W_base C_lift W_lift B_bit W_bit h_base hC h_lift hB h_bit

end R1031
end ECDLP
