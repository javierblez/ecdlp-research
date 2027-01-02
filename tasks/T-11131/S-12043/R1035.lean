import Mathlib.Tactic

namespace ECDLP
namespace R1035

/-!
# R1035 Step 3: Single-bit `Omega(sqrt(r/6) / B_bit)` collapse
(`ECDLP.R1035.H3`)

Target family: prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, `b ≠ 0`, prime order `r > 3`, cofactor `h = 1`,
`phi(x,y) = (beta x, y)`, `G_6 = <-1, phi>`.

Given `k_bit <= B_bit`, recorded work `W_rec = B_bit * C_lsb`, and the
Step-2 bound `24 * c * k_bit^2 * C_lsb^2 >= r - 1`, scaling up from
`k_bit` to the recovery bit budget `B_bit` preserves the floor
`24 * c * B_bit^2 * C_lsb^2 >= r - 1`, and rewriting `W_rec = B_bit * C_lsb`
gives `24 * c * W_rec^2 >= r - 1`.

Evidence status: proved algebraic implication conditional on the Step-2
floor and `k_bit <= B_bit`.
-/

/-- `ECDLP.R1035.H3`: single-bit recovery work collapse under the
Lange-Winterhof-style bit-budget scaling `k_bit <= B_bit`. -/
theorem H3 (r c k_bit B_bit C_lsb W_rec : Nat)
    (hk : k_bit <= B_bit)
    (hW : W_rec = B_bit * C_lsb)
    (hbase : 24 * c * k_bit ^ 2 * C_lsb ^ 2 >= r - 1) :
    24 * c * B_bit ^ 2 * C_lsb ^ 2 >= r - 1 ∧
      24 * c * W_rec ^ 2 >= r - 1 := by
  have hsq : k_bit ^ 2 <= B_bit ^ 2 := Nat.pow_le_pow_left hk 2
  have hmul : k_bit ^ 2 * C_lsb ^ 2 <= B_bit ^ 2 * C_lsb ^ 2 :=
    Nat.mul_le_mul_right (C_lsb ^ 2) hsq
  have hscaled : 24 * c * k_bit ^ 2 * C_lsb ^ 2 <=
      24 * c * B_bit ^ 2 * C_lsb ^ 2 := by
    have h := Nat.mul_le_mul_left (24 * c) hmul
    simpa [Nat.mul_assoc] using h
  have hfirst : 24 * c * B_bit ^ 2 * C_lsb ^ 2 >= r - 1 :=
    le_trans hbase hscaled
  have hWeq : W_rec ^ 2 = B_bit ^ 2 * C_lsb ^ 2 := by
    rw [hW]
    ring
  have hsecond : 24 * c * W_rec ^ 2 >= r - 1 := by
    rw [hWeq]
    simpa [Nat.mul_assoc] using hfirst
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `ECDLP.R1035.H3`. -/
theorem main (r c k_bit B_bit C_lsb W_rec : Nat)
    (hk : k_bit <= B_bit)
    (hW : W_rec = B_bit * C_lsb)
    (hbase : 24 * c * k_bit ^ 2 * C_lsb ^ 2 >= r - 1) :
    24 * c * B_bit ^ 2 * C_lsb ^ 2 >= r - 1 ∧
      24 * c * W_rec ^ 2 >= r - 1 :=
  H3 r c k_bit B_bit C_lsb W_rec hk hW hbase

end R1035
end ECDLP
