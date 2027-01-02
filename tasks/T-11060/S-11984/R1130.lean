import Mathlib.Tactic

namespace ECDLP
namespace R1130

/-! # R1130 Step 3: Rare Rank-Drop Collapse (`ECDLP.R1130.H3`)

General prime-field setting (exact family parameters, evidence status:
verified conditional algebraic implications over the Xedni calculus model):
* $E/\mathbb{F}_p : y^2 = x^3 + a x + b$ ($p > 3$,
  $4a^3 + 27b^2 \not\equiv 0 \pmod p$) with prime-order subgroup
  $\langle P\rangle$ of order $r$.
* Lifted-point count $k \ge \rho+1$ and $k \ge 1$, base bit-length
  $B_p \ge 1$, coefficient-height growth $B_{\mathrm{coeff}} \ge k B_p$
  with $C_{\mathrm{lift}} \ge B_{\mathrm{coeff}}$, and shift/rarity data
  `num >= 1`, `N_sieve * num >= den`, with the rare rank-drop hypothesis
  `den ^ 2 >= num ^ 2 * r`.
* Work bounds $W_{\mathrm{lift}} \ge N_{\mathrm{sieve}} C_{\mathrm{lift}}$,
  $W_{\mathrm{rel}} \ge k^2$, $W_{\mathrm{tot}} \ge W_{\mathrm{lift}} + W_{\mathrm{rel}}$.

`H3` proves that under these hypotheses total Xedni calculus work collapses
to
  `W_tot ^ 2 >= (k * B_p) ^ 2 * r` and `W_tot ^ 2 >= r`.
The rare rank-drop inequality is an explicit model hypothesis, not an
unconditional rank-drop theorem.
-/

/-- Rank-drop rarity and coefficient-height work bound (`ECDLP.R1130.H2`)
used by `H3`. -/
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
  have hk2 : k ^ 2 >= (rho + 1) ^ 2 := Nat.pow_le_pow_left h_k 2
  have hrel : W_rel >= (rho + 1) ^ 2 := le_trans hk2 h_rel
  have hN1 : N_sieve * B_coeff <= N_sieve * C_lift :=
    Nat.mul_le_mul_left N_sieve h_C
  have hN2 : N_sieve * (k * B_p) <= N_sieve * B_coeff :=
    Nat.mul_le_mul_left N_sieve h_Bcoeff
  have hlift_base : N_sieve * (k * B_p) <= W_lift :=
    le_trans hN2 (le_trans hN1 h_lift)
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

/-- `ECDLP.R1130.H3`: rare rank-drop collapse of total Xedni work. -/
theorem H3 (k rho B_p B_coeff C_lift N_sieve num den
    W_lift W_rel W_tot r : Nat)
    (h_k1 : k >= 1)
    (h_k : k >= rho + 1)
    (h_Bp : B_p >= 1)
    (h_Bcoeff : B_coeff >= k * B_p)
    (h_C : C_lift >= B_coeff)
    (h_num : num >= 1)
    (h_sieve : N_sieve * num >= den)
    (h_lift : W_lift >= N_sieve * C_lift)
    (h_rel : W_rel >= k ^ 2)
    (h_tot : W_tot >= W_lift + W_rel)
    (h_rarity : den ^ 2 >= num ^ 2 * r) :
    W_tot ^ 2 >= (k * B_p) ^ 2 * r ∧ W_tot ^ 2 >= r := by
  -- Apply H2 to get the rarity-weighted linear work bound.
  have h2 := H2 k rho B_p B_coeff C_lift N_sieve num den
    W_lift W_rel W_tot h_k h_Bp h_Bcoeff h_C h_num h_sieve h_lift
    h_rel h_tot
  -- Drop the nonnegative relation-finding term.
  have hlin : num * W_tot >= den * (k * B_p) := by
    have hle : den * (k * B_p) <=
        den * (k * B_p) + num * (rho + 1) ^ 2 := Nat.le_add_right _ _
    exact le_trans hle h2
  -- Square the linear lower bound.
  have hsq1 : (num * W_tot) ^ 2 >= (den * (k * B_p)) ^ 2 :=
    Nat.pow_le_pow_left hlin 2
  -- Rewrite both sides.
  have hsq1' : num ^ 2 * W_tot ^ 2 >= den ^ 2 * (k * B_p) ^ 2 := by
    have hEqL : (num * W_tot) ^ 2 = num ^ 2 * W_tot ^ 2 := by ring
    have hEqR : (den * (k * B_p)) ^ 2 = den ^ 2 * (k * B_p) ^ 2 := by ring
    rw [hEqL, hEqR] at hsq1
    exact hsq1
  -- Use rarity den^2 >= num^2 * r.
  have hrar_mul : den ^ 2 * (k * B_p) ^ 2 >=
      (num ^ 2 * r) * (k * B_p) ^ 2 :=
    Nat.mul_le_mul_right ((k * B_p) ^ 2) h_rarity
  have hrar_eq : (num ^ 2 * r) * (k * B_p) ^ 2 =
      num ^ 2 * ((k * B_p) ^ 2 * r) := by ring
  have hsq2 : num ^ 2 * W_tot ^ 2 >=
      num ^ 2 * ((k * B_p) ^ 2 * r) := by
    rw [hrar_eq] at hrar_mul
    exact le_trans hrar_mul hsq1'
  -- Cancel the positive factor num^2.
  have hnum_pos : 0 < num ^ 2 := by
    have hnpos : 0 < num := by omega
    exact pow_pos hnpos 2
  have hcollapse : W_tot ^ 2 >= (k * B_p) ^ 2 * r :=
    Nat.le_of_mul_le_mul_left hsq2 hnum_pos
  -- Since k >= 1 and B_p >= 1, (k*B_p)^2 >= 1, hence W_tot^2 >= r.
  have hkBp : k * B_p >= 1 := Nat.mul_le_mul h_k1 h_Bp
  have hkBp_sq : (k * B_p) ^ 2 >= 1 := by
    have hpow : 1 ^ 2 <= (k * B_p) ^ 2 := Nat.pow_le_pow_left hkBp 2
    simpa using hpow
  have hr_le : (k * B_p) ^ 2 * r >= r := by
    have : 1 * r <= (k * B_p) ^ 2 * r :=
      Nat.mul_le_mul_right r hkBp_sq
    simpa using this
  exact ⟨hcollapse, le_trans hr_le hcollapse⟩

/-- `main` alias for `H3`. -/
theorem main (k rho B_p B_coeff C_lift N_sieve num den
    W_lift W_rel W_tot r : Nat)
    (h_k1 : k >= 1)
    (h_k : k >= rho + 1)
    (h_Bp : B_p >= 1)
    (h_Bcoeff : B_coeff >= k * B_p)
    (h_C : C_lift >= B_coeff)
    (h_num : num >= 1)
    (h_sieve : N_sieve * num >= den)
    (h_lift : W_lift >= N_sieve * C_lift)
    (h_rel : W_rel >= k ^ 2)
    (h_tot : W_tot >= W_lift + W_rel)
    (h_rarity : den ^ 2 >= num ^ 2 * r) :
    W_tot ^ 2 >= (k * B_p) ^ 2 * r ∧ W_tot ^ 2 >= r :=
  H3 k rho B_p B_coeff C_lift N_sieve num den
    W_lift W_rel W_tot r h_k1 h_k h_Bp h_Bcoeff h_C h_num h_sieve
    h_lift h_rel h_tot h_rarity

end R1130
end ECDLP
