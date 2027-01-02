import Mathlib.Tactic

namespace ECDLP
namespace R1130

/-! # R1130 Step 2: Rank-Drop Rarity & Coefficient-Height Conservation (`ECDLP.R1130.H2`)

General prime-field setting (exact family parameters, evidence status:
verified algebraic cost implications over the Xedni calculus model):
* $E/\mathbb{F}_p : y^2 = x^3 + a x + b$ ($p > 3$,
  $4a^3 + 27b^2 \not\equiv 0 \pmod p$) and prime-order subgroup
  $\langle P\rangle$ of order $r$.
* Mordell-Weil rank dimension condition `k >= rho + 1`.
* Base-field bit size `B_p >= 1`.  Cubic interpolation of a lifted curve
  through `k` points over $\mathbb{F}_p$ forces coefficient bit-length
  growth `B_coeff >= k * B_p` (the Jacobson--Koblitz--Stein--Teske--Zuylen
  coefficient-height growth input), and lift cost satisfies
  `C_lift >= B_coeff`.
* Rank-drop rarity parameter `num / den` satisfies `num >= 1` and
  `N_sieve * num >= den`.
* Work bounds: `W_lift >= N_sieve * C_lift`, `W_rel >= k ^ 2`, and
  `W_tot >= W_lift + W_rel`.

The theorem proves the conditional total-work lower bound
  `num * W_tot >= den * (k * B_p) + num * (rho + 1) ^ 2`.
The rarity and coefficient-height premises are explicit hypotheses, not
claims of an unconditional rank-drop probability theorem.
-/

/-- `ECDLP.R1130.H2`: rank-drop rarity and cubic-interpolation
coefficient-height conservation. -/
theorem H2 (k rho B_p B_coeff C_lift N_sieve num den
    W_lift W_rel W_tot : Nat)
    (h_k : k >= rho + 1)
    (_h_Bp : B_p >= 1)
    (h_Bcoeff : B_coeff >= k * B_p)
    (h_C : C_lift >= B_coeff)
    (_h_num : num >= 1)
    (h_sieve : N_sieve * num >= den)
    (h_lift : W_lift >= N_sieve * C_lift)
    (h_rel : W_rel >= k ^ 2)
    (h_tot : W_tot >= W_lift + W_rel) :
    num * W_tot >= den * (k * B_p) + num * (rho + 1) ^ 2 := by
  -- Rank dimension gives W_rel >= (rho+1)^2.
  have hk2 : k ^ 2 >= (rho + 1) ^ 2 :=
    Nat.pow_le_pow_left h_k 2
  have hrel : W_rel >= (rho + 1) ^ 2 := le_trans hk2 h_rel
  -- Coefficient-height chain: W_lift >= N_sieve * (k * B_p).
  have hN1 : N_sieve * B_coeff <= N_sieve * C_lift :=
    Nat.mul_le_mul_left N_sieve h_C
  have hN2 : N_sieve * (k * B_p) <= N_sieve * B_coeff :=
    Nat.mul_le_mul_left N_sieve h_Bcoeff
  have hlift_base : N_sieve * (k * B_p) <= W_lift :=
    le_trans hN2 (le_trans hN1 h_lift)
  -- Rarity multiplies the lifting lower bound by num >= den/N_sieve.
  have hlift_num : num * W_lift >= den * (k * B_p) := by
    have h1 : num * (N_sieve * (k * B_p)) <= num * W_lift :=
      Nat.mul_le_mul_left num hlift_base
    have hEq : num * (N_sieve * (k * B_p)) =
        (N_sieve * num) * (k * B_p) := by ring
    have h2 : den * (k * B_p) <= (N_sieve * num) * (k * B_p) :=
      Nat.mul_le_mul_right (k * B_p) h_sieve
    calc
      den * (k * B_p) <= (N_sieve * num) * (k * B_p) := h2
      _ = num * (N_sieve * (k * B_p)) := by rw [hEq]
      _ <= num * W_lift := h1
  -- Add the relation-finding term and transfer to W_tot.
  have hrel_num : num * (rho + 1) ^ 2 <= num * W_rel :=
    Nat.mul_le_mul_left num hrel
  have hsum : den * (k * B_p) + num * (rho + 1) ^ 2 <=
      num * (W_lift + W_rel) := by
    have hEq : num * (W_lift + W_rel) = num * W_lift + num * W_rel := by ring
    rw [hEq]
    exact Nat.add_le_add hlift_num hrel_num
  have htot : num * (W_lift + W_rel) <= num * W_tot :=
    Nat.mul_le_mul_left num h_tot
  exact le_trans hsum htot

/-- `main` alias for `H2`. -/
theorem main (k rho B_p B_coeff C_lift N_sieve num den
    W_lift W_rel W_tot : Nat)
    (h_k : k >= rho + 1)
    (h_Bp : B_p >= 1)
    (h_Bcoeff : B_coeff >= k * B_p)
    (h_C : C_lift >= B_coeff)
    (h_num : num >= 1)
    (h_sieve : N_sieve * num >= den)
    (h_lift : W_lift >= N_sieve * C_lift)
    (h_rel : W_rel >= k ^ 2)
    (h_tot : W_tot >= W_lift + W_rel) :
    num * W_tot >= den * (k * B_p) + num * (rho + 1) ^ 2 :=
  H2 k rho B_p B_coeff C_lift N_sieve num den W_lift W_rel W_tot
    h_k h_Bp h_Bcoeff h_C h_num h_sieve h_lift h_rel h_tot

end R1130
end ECDLP
