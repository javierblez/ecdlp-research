import Mathlib
import Mathlib.Tactic.Ring

/-!
# ECDLP.R1029 — G6-quotient Maurer CDH-to-ECDLP reduction barriers

Wave R1029 analyzes Maurer's CDH-to-ECDLP implicit-representation reduction
for prime-order `j = 0` CM curves `E_b / F_p : y^2 = x^3 + b` over
pseudo-Mersenne primes `p = 2^k - c`, with the order-6 automorphism group
`G6 = <-1, phi>`.  The group quotient has `(r - 1) / 6` non-identity orbits,
so the calibrated order-6 Pollard-rho step baseline satisfies `6 W^2 >= r - 1`.

This file records the arithmetic cores of the three reduction steps:
* `H1` — CDH query and smooth-factor work conservation;
* `H2` — auxiliary-curve smoothness search and Hasse-interval AM-GM tradeoff;
* `H3` — the `Omega(sqrt(r/6))` collapse when either no sub-square-root CDH
  oracle or no smooth auxiliary curve with `B < r - 1` is available.

All proofs use only natural-number arithmetic, with zero `sorry` and zero
custom axioms.
-/

namespace ECDLP.R1029

/-- Monotonicity of squaring on `Nat`. -/
lemma sq_le_sq {a b : ℕ} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  Nat.pow_le_pow_left h 2

/-- `a^2 + b^2 <= (a + b)^2` on `Nat`. -/
lemma sum_sq_le_add_sq (a b : ℕ) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
  have hEq : (a + b) ^ 2 = a ^ 2 + (2 * a * b + b ^ 2) := by ring
  have hmono : a ^ 2 + b ^ 2 ≤ a ^ 2 + (2 * a * b + b ^ 2) := by
    apply Nat.add_le_add_left
    exact Nat.le_add_left (b ^ 2) (2 * a * b)
  calc
    a ^ 2 + b ^ 2 ≤ a ^ 2 + (2 * a * b + b ^ 2) := hmono
    _ = (a + b) ^ 2 := hEq.symm

/-- Exact integer AM-GM `4ab <= (a+b)^2` on `Nat`. -/
lemma four_mul_le_sq_add (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h2 : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
    rcases Nat.le_total a b with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have hEq : a ^ 2 + (a + d) ^ 2 = 2 * a * (a + d) + d ^ 2 := by ring
      have hnonneg : 0 ≤ d ^ 2 := Nat.zero_le _
      calc
        2 * a * (a + d) = (2 * a * (a + d) + d ^ 2) - d ^ 2 := by omega
        _ ≤ 2 * a * (a + d) + d ^ 2 := by omega
        _ = a ^ 2 + (a + d) ^ 2 := hEq.symm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have hEq : (b + d) ^ 2 + b ^ 2 = 2 * (b + d) * b + d ^ 2 := by ring
      calc
        2 * (b + d) * b = (2 * (b + d) * b + d ^ 2) - d ^ 2 := by omega
        _ ≤ 2 * (b + d) * b + d ^ 2 := by omega
        _ = (b + d) ^ 2 + b ^ 2 := hEq.symm
  have hsq : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
  calc
    4 * a * b = 2 * a * b + 2 * a * b := by ring
    _ ≤ 2 * a * b + (a ^ 2 + b ^ 2) :=
      Nat.add_le_add_left h2 (2 * a * b)
    _ = a ^ 2 + 2 * a * b + b ^ 2 := by ring
    _ = (a + b) ^ 2 := hsq.symm

/-- R1029 Step 1: `G6`-quotient Maurer-Wolf implicit-representation CDH
query and smooth-factor conservation.

For natural numbers `c_op, b, Q_CDH, C_CDH, W_ora, W_sub, B, W_tot, c, r`
satisfying `1 <= c_op`, `1 <= b`, `c_op * b <= Q_CDH`, `1 <= C_CDH`,
`Q_CDH * C_CDH <= W_ora`, `B <= W_sub^2`, `W_ora + W_sub <= W_tot`, and the
`G6`-accelerated generic CDH floor `r - 1 <= 6 * c * C_CDH^2`, we prove:
1. `c_op * b * C_CDH + W_sub <= W_tot`;
2. `(c_op * b * C_CDH)^2 + B <= W_tot^2`;
3. `(c_op * b)^2 * (r - 1) + 6 * c * B <= 6 * c * W_tot^2` and
   `r - 1 <= 6 * c * W_tot^2`.
-/
theorem H1
    (c_op b Q_CDH C_CDH W_ora W_sub B W_tot c r : ℕ)
    (hcop : 1 ≤ c_op)
    (hb : 1 ≤ b)
    (hQ : c_op * b ≤ Q_CDH)
    (hC : 1 ≤ C_CDH)
    (hora : Q_CDH * C_CDH ≤ W_ora)
    (hB : B ≤ W_sub ^ 2)
    (htot : W_ora + W_sub ≤ W_tot)
    (hCDH : r - 1 ≤ 6 * c * C_CDH ^ 2) :
    c_op * b * C_CDH + W_sub ≤ W_tot ∧
      (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 ∧
      ((c_op * b) ^ 2 * (r - 1) + 6 * c * B ≤ 6 * c * W_tot ^ 2 ∧
        r - 1 ≤ 6 * c * W_tot ^ 2) := by
  -- (i) query-count accounting
  have hx_le_qc : c_op * b * C_CDH ≤ Q_CDH * C_CDH :=
    Nat.mul_le_mul_right C_CDH hQ
  have hx_le_ora : c_op * b * C_CDH ≤ W_ora :=
    le_trans hx_le_qc hora
  have hxw_le_ora : c_op * b * C_CDH + W_sub ≤ W_ora + W_sub :=
    Nat.add_le_add_right hx_le_ora W_sub
  have hpart1 : c_op * b * C_CDH + W_sub ≤ W_tot :=
    le_trans hxw_le_ora htot
  -- (ii) squared work + smoothness factor
  have hB_le : B ≤ W_sub ^ 2 := hB
  have hsum : (c_op * b * C_CDH) ^ 2 + B ≤
      (c_op * b * C_CDH) ^ 2 + W_sub ^ 2 :=
    Nat.add_le_add_left hB_le _
  have hamgm : (c_op * b * C_CDH) ^ 2 + W_sub ^ 2 ≤
      (c_op * b * C_CDH + W_sub) ^ 2 :=
    sum_sq_le_add_sq _ _
  have hsq_le : (c_op * b * C_CDH + W_sub) ^ 2 ≤ W_tot ^ 2 :=
    sq_le_sq hpart1
  have hpart2 : (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 :=
    le_trans hsum (le_trans hamgm hsq_le)
  -- (iii) oracle-branch collapse under the G6-accelerated CDH floor
  have hYsq_mul : (c_op * b) ^ 2 * (r - 1) ≤
      (c_op * b) ^ 2 * (6 * c * C_CDH ^ 2) :=
    Nat.mul_le_mul_left ((c_op * b) ^ 2) hCDH
  have hid : (c_op * b) ^ 2 * (6 * c * C_CDH ^ 2) =
      6 * c * (c_op * b * C_CDH) ^ 2 := by ring
  have hYsq_rew : (c_op * b) ^ 2 * (r - 1) ≤
      6 * c * (c_op * b * C_CDH) ^ 2 := by
    calc
      (c_op * b) ^ 2 * (r - 1)
          ≤ (c_op * b) ^ 2 * (6 * c * C_CDH ^ 2) := hYsq_mul
      _ = 6 * c * (c_op * b * C_CDH) ^ 2 := hid
  have hpart2_scaled : 6 * c * ((c_op * b * C_CDH) ^ 2 + B) ≤
      6 * c * W_tot ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hpart2
  have hdist : 6 * c * ((c_op * b * C_CDH) ^ 2 + B) =
      6 * c * (c_op * b * C_CDH) ^ 2 + 6 * c * B := by ring
  have hsumB : (c_op * b) ^ 2 * (r - 1) + 6 * c * B ≤
      6 * c * (c_op * b * C_CDH) ^ 2 + 6 * c * B :=
    Nat.add_le_add_right hYsq_rew (6 * c * B)
  have hpart3a : (c_op * b) ^ 2 * (r - 1) + 6 * c * B ≤
      6 * c * W_tot ^ 2 := by
    calc
      (c_op * b) ^ 2 * (r - 1) + 6 * c * B
          ≤ 6 * c * (c_op * b * C_CDH) ^ 2 + 6 * c * B := hsumB
      _ = 6 * c * ((c_op * b * C_CDH) ^ 2 + B) := hdist.symm
      _ ≤ 6 * c * W_tot ^ 2 := hpart2_scaled
  -- positivity of the oracle-call factor gives `r - 1 <= Q^2 (r - 1)`
  have hYpos : 1 ≤ c_op * b := by
    have h := Nat.mul_le_mul hcop hb
    simpa using h
  have hY2pos : 1 ≤ (c_op * b) ^ 2 := by
    have h := Nat.pow_le_pow_left hYpos 2
    simpa using h
  have hR_le : r - 1 ≤ (c_op * b) ^ 2 * (r - 1) := by
    have h := Nat.mul_le_mul_right (r - 1) hY2pos
    simpa using h
  have hR_le_sum : r - 1 ≤
      (c_op * b) ^ 2 * (r - 1) + 6 * c * B :=
    le_trans hR_le (Nat.le_add_right _ _)
  have hpart3b : r - 1 ≤ 6 * c * W_tot ^ 2 :=
    le_trans hR_le_sum hpart3a
  exact ⟨hpart1, hpart2, hpart3a, hpart3b⟩

/-- R1029 Step 2: `G6`-quotient auxiliary-curve smoothness search and
Hasse-interval AM-GM tradeoff conservation.

For natural numbers `num, den, N_cand, C_SEA, W_find, B, W_sub, W_all, c, r`
satisfying `1 <= num`, `1 <= den`, `den <= N_cand * num`, `1 <= C_SEA`,
`N_cand * C_SEA <= W_find`, `B <= 6 * c * W_sub^2`,
`W_find + W_sub <= W_all`, and the smoothness-search tradeoff
`r - 1 <= W_find^2 * B`, we prove:
1. `den * C_SEA <= num * W_find`;
2. `6 * c * (den * C_SEA)^2 + num^2 * B <= 6 * c * (num * W_all)^2`;
3. `16 * (r - 1) <= 6 * c * W_all^4`.
-/
theorem H2
    (num den N_cand C_SEA W_find B W_sub W_all c r : ℕ)
    (hnum : 1 ≤ num)
    (hden : 1 ≤ den)
    (hN : den ≤ N_cand * num)
    (hC : 1 ≤ C_SEA)
    (hfind : N_cand * C_SEA ≤ W_find)
    (hB : B ≤ 6 * c * W_sub ^ 2)
    (htot : W_find + W_sub ≤ W_all)
    (hR : r - 1 ≤ W_find ^ 2 * B) :
    den * C_SEA ≤ num * W_find ∧
      6 * c * (den * C_SEA) ^ 2 + num ^ 2 * B ≤
        6 * c * (num * W_all) ^ 2 ∧
      16 * (r - 1) ≤ 6 * c * W_all ^ 4 := by
  -- (i) smoothness density scaled by the point-count cost
  have hdenC : den * C_SEA ≤ (N_cand * num) * C_SEA :=
    Nat.mul_le_mul_right C_SEA hN
  have hrew : (N_cand * num) * C_SEA = num * (N_cand * C_SEA) := by ring
  have hfind_scaled : num * (N_cand * C_SEA) ≤ num * W_find :=
    Nat.mul_le_mul_left num hfind
  have hpart1 : den * C_SEA ≤ num * W_find := by
    calc
      den * C_SEA ≤ (N_cand * num) * C_SEA := hdenC
      _ = num * (N_cand * C_SEA) := hrew
      _ ≤ num * W_find := hfind_scaled
  -- (ii) squared search plus smoothness cost
  have hD_le_A : den * C_SEA ≤ num * W_find := hpart1
  have hDsq : (den * C_SEA) ^ 2 ≤ (num * W_find) ^ 2 :=
    sq_le_sq hD_le_A
  have hA_scaled : 6 * c * (den * C_SEA) ^ 2 ≤
      6 * c * (num * W_find) ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hDsq
  have hB_scaled_mul : num ^ 2 * B ≤ num ^ 2 * (6 * c * W_sub ^ 2) :=
    Nat.mul_le_mul_left (num ^ 2) hB
  have hB_rew : num ^ 2 * (6 * c * W_sub ^ 2) =
      6 * c * (num * W_sub) ^ 2 := by ring
  have hB_scaled : num ^ 2 * B ≤ 6 * c * (num * W_sub) ^ 2 := by
    calc
      num ^ 2 * B ≤ num ^ 2 * (6 * c * W_sub ^ 2) := hB_scaled_mul
      _ = 6 * c * (num * W_sub) ^ 2 := hB_rew
  have hsum1 : 6 * c * (den * C_SEA) ^ 2 + num ^ 2 * B ≤
      6 * c * (num * W_find) ^ 2 + 6 * c * (num * W_sub) ^ 2 :=
    Nat.add_le_add hA_scaled hB_scaled
  have hcombine : 6 * c * (num * W_find) ^ 2 +
      6 * c * (num * W_sub) ^ 2 =
      6 * c * ((num * W_find) ^ 2 + (num * W_sub) ^ 2) := by ring
  have hamgm : (num * W_find) ^ 2 + (num * W_sub) ^ 2 ≤
      (num * W_find + num * W_sub) ^ 2 :=
    sum_sq_le_add_sq _ _
  have hsumfac : num * W_find + num * W_sub = num * (W_find + W_sub) := by ring
  have hW_le : num * W_find + num * W_sub ≤ num * W_all := by
    calc
      num * W_find + num * W_sub = num * (W_find + W_sub) := hsumfac
      _ ≤ num * W_all := Nat.mul_le_mul_left num htot
  have hsum_sq_le : (num * W_find + num * W_sub) ^ 2 ≤
      (num * W_all) ^ 2 := sq_le_sq hW_le
  have hA_B_le : (num * W_find) ^ 2 + (num * W_sub) ^ 2 ≤
      (num * W_all) ^ 2 := le_trans hamgm hsum_sq_le
  have hpart2 : 6 * c * (den * C_SEA) ^ 2 + num ^ 2 * B ≤
      6 * c * (num * W_all) ^ 2 := by
    calc
      6 * c * (den * C_SEA) ^ 2 + num ^ 2 * B
          ≤ 6 * c * (num * W_find) ^ 2 + 6 * c * (num * W_sub) ^ 2 := hsum1
      _ = 6 * c * ((num * W_find) ^ 2 + (num * W_sub) ^ 2) := hcombine
      _ ≤ 6 * c * (num * W_all) ^ 2 :=
        Nat.mul_le_mul_left (6 * c) hA_B_le
  -- (iii) AM-GM balance under the smoothness-search tradeoff
  have hR1 : r - 1 ≤ W_find ^ 2 * (6 * c * W_sub ^ 2) :=
    le_trans hR (Nat.mul_le_mul_left (W_find ^ 2) hB)
  have hR2 : r - 1 ≤ 6 * c * (W_find * W_sub) ^ 2 := by
    calc
      r - 1 ≤ W_find ^ 2 * (6 * c * W_sub ^ 2) := hR1
      _ = 6 * c * (W_find * W_sub) ^ 2 := by ring
  have h16R : 16 * (r - 1) ≤ 16 * (6 * c * (W_find * W_sub) ^ 2) :=
    Nat.mul_le_mul_left 16 hR2
  have hamgm4 : 4 * W_find * W_sub ≤ (W_find + W_sub) ^ 2 :=
    four_mul_le_sq_add W_find W_sub
  have hamgm4sq : (4 * W_find * W_sub) ^ 2 ≤
      ((W_find + W_sub) ^ 2) ^ 2 :=
    sq_le_sq hamgm4
  have hAMGM : 16 * (W_find * W_sub) ^ 2 ≤ (W_find + W_sub) ^ 4 := by
    calc
      16 * (W_find * W_sub) ^ 2 = (4 * W_find * W_sub) ^ 2 := by ring
      _ ≤ ((W_find + W_sub) ^ 2) ^ 2 := hamgm4sq
      _ = (W_find + W_sub) ^ 4 := by ring
  have hAMGW : 16 * (W_find * W_sub) ^ 2 ≤ W_all ^ 4 :=
    le_trans hAMGM (Nat.pow_le_pow_left htot 4)
  have hpart3 : 16 * (r - 1) ≤ 6 * c * W_all ^ 4 := by
    calc
      16 * (r - 1)
          ≤ 16 * (6 * c * (W_find * W_sub) ^ 2) := h16R
      _ = 6 * c * (16 * (W_find * W_sub) ^ 2) := by ring
      _ ≤ 6 * c * W_all ^ 4 := Nat.mul_le_mul_left (6 * c) hAMGW
  exact ⟨hpart1, hpart2, hpart3⟩

/-- R1029 Step 3, oracle branch: if the `G6`-accelerated generic CDH floor
`r - 1 <= 6 * c * C_CDH^2` holds and `1 <= Q_CDH`, `Q_CDH * C_CDH <= W_tot`,
then `Q_CDH^2 * (r - 1) <= 6 * c * W_tot^2` and `r - 1 <= 6 * c * W_tot^2`.
-/
theorem H3_oracle
    (r c Q_CDH C_CDH W_tot : ℕ)
    (hQ : 1 ≤ Q_CDH)
    (hCDH : r - 1 ≤ 6 * c * C_CDH ^ 2)
    (hQtot : Q_CDH * C_CDH ≤ W_tot) :
    Q_CDH ^ 2 * (r - 1) ≤ 6 * c * W_tot ^ 2 ∧
      r - 1 ≤ 6 * c * W_tot ^ 2 := by
  have h1 : Q_CDH ^ 2 * (r - 1) ≤
      Q_CDH ^ 2 * (6 * c * C_CDH ^ 2) :=
    Nat.mul_le_mul_left (Q_CDH ^ 2) hCDH
  have hid : Q_CDH ^ 2 * (6 * c * C_CDH ^ 2) =
      6 * c * (Q_CDH * C_CDH) ^ 2 := by ring
  have hsq : (Q_CDH * C_CDH) ^ 2 ≤ W_tot ^ 2 := sq_le_sq hQtot
  have hmul : 6 * c * (Q_CDH * C_CDH) ^ 2 ≤ 6 * c * W_tot ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hsq
  have hA : Q_CDH ^ 2 * (r - 1) ≤ 6 * c * W_tot ^ 2 := by
    calc
      Q_CDH ^ 2 * (r - 1)
          ≤ Q_CDH ^ 2 * (6 * c * C_CDH ^ 2) := h1
      _ = 6 * c * (Q_CDH * C_CDH) ^ 2 := hid
      _ ≤ 6 * c * W_tot ^ 2 := hmul
  have hQ2pos : 1 ≤ Q_CDH ^ 2 := by
    have h := Nat.pow_le_pow_left hQ 2
    simpa using h
  have hRle : r - 1 ≤ Q_CDH ^ 2 * (r - 1) := by
    have h := Nat.mul_le_mul_right (r - 1) hQ2pos
    simpa using h
  exact ⟨hA, le_trans hRle hA⟩

/-- R1029 Step 3, auxiliary-curve branch: if no smooth auxiliary curve with
`B < r - 1` is available, i.e. `r - 1 <= B`, `B <= 6 * c * W_sub^2` and
`W_sub <= W_tot`, then `r - 1 <= 6 * c * W_tot^2`. -/
theorem H3_aux
    (r c B W_sub W_tot : ℕ)
    (hB : r - 1 ≤ B)
    (hBsub : B ≤ 6 * c * W_sub ^ 2)
    (hsub : W_sub ≤ W_tot) :
    r - 1 ≤ 6 * c * W_tot ^ 2 := by
  have hstep1 : r - 1 ≤ 6 * c * W_sub ^ 2 := le_trans hB hBsub
  have hWsq : W_sub ^ 2 ≤ W_tot ^ 2 := sq_le_sq hsub
  have hmul : 6 * c * W_sub ^ 2 ≤ 6 * c * W_tot ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hWsq
  exact le_trans hstep1 hmul

/-- R1029 Step 3: `G6`-quotient Maurer-Wolf `Omega(sqrt(r/6))` collapse.
With both branch hypotheses present, the oracle branch yields
`Q_CDH^2 * (r - 1) <= 6 * c * W_tot^2` and the auxiliary-curve branch yields
the collapse `r - 1 <= 6 * c * W_tot^2`. -/
theorem H3
    (r c Q_CDH C_CDH W_tot B W_sub : ℕ)
    (hQ : 1 ≤ Q_CDH)
    (hCDH : r - 1 ≤ 6 * c * C_CDH ^ 2)
    (hQtot : Q_CDH * C_CDH ≤ W_tot)
    (hB : r - 1 ≤ B)
    (hBsub : B ≤ 6 * c * W_sub ^ 2)
    (hsub : W_sub ≤ W_tot) :
    Q_CDH ^ 2 * (r - 1) ≤ 6 * c * W_tot ^ 2 ∧
      r - 1 ≤ 6 * c * W_tot ^ 2 := by
  have ho := H3_oracle r c Q_CDH C_CDH W_tot hQ hCDH hQtot
  have ha := H3_aux r c B W_sub W_tot hB hBsub hsub
  exact ⟨ho.1, ha⟩

/-- Disjunctive form of `H3`: either branch alone gives the collapse. -/
theorem H3_disj
    (r c Q_CDH C_CDH W_tot B W_sub : ℕ) :
    (1 ≤ Q_CDH → r - 1 ≤ 6 * c * C_CDH ^ 2 →
        Q_CDH * C_CDH ≤ W_tot →
        Q_CDH ^ 2 * (r - 1) ≤ 6 * c * W_tot ^ 2 ∧
          r - 1 ≤ 6 * c * W_tot ^ 2) ∧
      (r - 1 ≤ B → B ≤ 6 * c * W_sub ^ 2 → W_sub ≤ W_tot →
        r - 1 ≤ 6 * c * W_tot ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro hQ hCDH hQtot
    exact H3_oracle r c Q_CDH C_CDH W_tot hQ hCDH hQtot
  · intro hB hBsub hsub
    exact H3_aux r c B W_sub W_tot hB hBsub hsub

/-- Main theorem of wave R1029 composing the three step results `H1`, `H2`
and `H3` (oracle plus auxiliary-curve branches) into the combined
CDH-to-ECDLP conservation package. -/
theorem main
    (c_op b Q_CDH C_CDH W_ora W_sub B W_tot c r
      num den N_cand C_SEA W_find W_all : ℕ)
    (hcop : 1 ≤ c_op)
    (hb : 1 ≤ b)
    (hQ : c_op * b ≤ Q_CDH)
    (hC : 1 ≤ C_CDH)
    (hora : Q_CDH * C_CDH ≤ W_ora)
    (hB1 : B ≤ W_sub ^ 2)
    (htot1 : W_ora + W_sub ≤ W_tot)
    (hCDH : r - 1 ≤ 6 * c * C_CDH ^ 2)
    (hnum : 1 ≤ num)
    (hden : 1 ≤ den)
    (hN : den ≤ N_cand * num)
    (hCsea : 1 ≤ C_SEA)
    (hfind : N_cand * C_SEA ≤ W_find)
    (hB2 : B ≤ 6 * c * W_sub ^ 2)
    (htot2 : W_find + W_sub ≤ W_all)
    (hR2 : r - 1 ≤ W_find ^ 2 * B)
    (hB3 : r - 1 ≤ B)
    (hsub3 : W_sub ≤ W_tot) :
    (c_op * b * C_CDH + W_sub ≤ W_tot ∧
      (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 ∧
      (c_op * b) ^ 2 * (r - 1) + 6 * c * B ≤ 6 * c * W_tot ^ 2 ∧
      r - 1 ≤ 6 * c * W_tot ^ 2) ∧
    (den * C_SEA ≤ num * W_find ∧
      6 * c * (den * C_SEA) ^ 2 + num ^ 2 * B ≤
        6 * c * (num * W_all) ^ 2 ∧
      16 * (r - 1) ≤ 6 * c * W_all ^ 4) ∧
    (Q_CDH ^ 2 * (r - 1) ≤ 6 * c * W_tot ^ 2 ∧
      r - 1 ≤ 6 * c * W_tot ^ 2) := by
  have h1 := H1 c_op b Q_CDH C_CDH W_ora W_sub B W_tot c r
    hcop hb hQ hC hora hB1 htot1 hCDH
  have h2 := H2 num den N_cand C_SEA W_find B W_sub W_all c r
    hnum hden hN hCsea hfind hB2 htot2 hR2
  have hQtot : Q_CDH * C_CDH ≤ W_tot := by
    have hWoraLe : W_ora ≤ W_tot :=
      le_trans (Nat.le_add_right W_ora W_sub) htot1
    exact le_trans hora hWoraLe
  have hcopb : 1 ≤ c_op * b := by
    have h := Nat.mul_le_mul hcop hb
    simpa using h
  have hQpos : 1 ≤ Q_CDH := le_trans hcopb hQ
  have h3o := H3_oracle r c Q_CDH C_CDH W_tot hQpos hCDH hQtot
  have h3a := H3_aux r c B W_sub W_tot hB3 hB2 hsub3
  exact ⟨h1, h2, ⟨h3o.1, h3a⟩⟩

end ECDLP.R1029

/-- Endpoint aliases matching the task naming convention. -/
theorem ECDLP_R1029_H1
    (c_op b Q_CDH C_CDH W_ora W_sub B W_tot c r : ℕ)
    (hcop : 1 ≤ c_op) (hb : 1 ≤ b) (hQ : c_op * b ≤ Q_CDH)
    (hC : 1 ≤ C_CDH) (hora : Q_CDH * C_CDH ≤ W_ora)
    (hB : B ≤ W_sub ^ 2) (htot : W_ora + W_sub ≤ W_tot)
    (hCDH : r - 1 ≤ 6 * c * C_CDH ^ 2) :
    c_op * b * C_CDH + W_sub ≤ W_tot ∧
      (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 ∧
      ((c_op * b) ^ 2 * (r - 1) + 6 * c * B ≤ 6 * c * W_tot ^ 2 ∧
        r - 1 ≤ 6 * c * W_tot ^ 2) :=
  ECDLP.R1029.H1 c_op b Q_CDH C_CDH W_ora W_sub B W_tot c r
    hcop hb hQ hC hora hB htot hCDH

theorem ECDLP_R1029_H2
    (num den N_cand C_SEA W_find B W_sub W_all c r : ℕ)
    (hnum : 1 ≤ num) (hden : 1 ≤ den) (hN : den ≤ N_cand * num)
    (hC : 1 ≤ C_SEA) (hfind : N_cand * C_SEA ≤ W_find)
    (hB : B ≤ 6 * c * W_sub ^ 2) (htot : W_find + W_sub ≤ W_all)
    (hR : r - 1 ≤ W_find ^ 2 * B) :
    den * C_SEA ≤ num * W_find ∧
      6 * c * (den * C_SEA) ^ 2 + num ^ 2 * B ≤
        6 * c * (num * W_all) ^ 2 ∧
      16 * (r - 1) ≤ 6 * c * W_all ^ 4 :=
  ECDLP.R1029.H2 num den N_cand C_SEA W_find B W_sub W_all c r
    hnum hden hN hC hfind hB htot hR

theorem ECDLP_R1029_H3
    (r c Q_CDH C_CDH W_tot B W_sub : ℕ)
    (hQ : 1 ≤ Q_CDH) (hCDH : r - 1 ≤ 6 * c * C_CDH ^ 2)
    (hQtot : Q_CDH * C_CDH ≤ W_tot) (hB : r - 1 ≤ B)
    (hBsub : B ≤ 6 * c * W_sub ^ 2) (hsub : W_sub ≤ W_tot) :
    Q_CDH ^ 2 * (r - 1) ≤ 6 * c * W_tot ^ 2 ∧
      r - 1 ≤ 6 * c * W_tot ^ 2 :=
  ECDLP.R1029.H3 r c Q_CDH C_CDH W_tot B W_sub
    hQ hCDH hQtot hB hBsub hsub

theorem ECDLP_R1029_main
    (c_op b Q_CDH C_CDH W_ora W_sub B W_tot c r
      num den N_cand C_SEA W_find W_all : ℕ)
    (hcop : 1 ≤ c_op) (hb : 1 ≤ b) (hQ : c_op * b ≤ Q_CDH)
    (hC : 1 ≤ C_CDH) (hora : Q_CDH * C_CDH ≤ W_ora)
    (hB1 : B ≤ W_sub ^ 2) (htot1 : W_ora + W_sub ≤ W_tot)
    (hCDH : r - 1 ≤ 6 * c * C_CDH ^ 2)
    (hnum : 1 ≤ num) (hden : 1 ≤ den)
    (hN : den ≤ N_cand * num) (hCsea : 1 ≤ C_SEA)
    (hfind : N_cand * C_SEA ≤ W_find)
    (hB2 : B ≤ 6 * c * W_sub ^ 2)
    (htot2 : W_find + W_sub ≤ W_all)
    (hR2 : r - 1 ≤ W_find ^ 2 * B)
    (hB3 : r - 1 ≤ B) (hsub3 : W_sub ≤ W_tot) :
    (c_op * b * C_CDH + W_sub ≤ W_tot ∧
      (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 ∧
      (c_op * b) ^ 2 * (r - 1) + 6 * c * B ≤ 6 * c * W_tot ^ 2 ∧
      r - 1 ≤ 6 * c * W_tot ^ 2) ∧
    (den * C_SEA ≤ num * W_find ∧
      6 * c * (den * C_SEA) ^ 2 + num ^ 2 * B ≤
        6 * c * (num * W_all) ^ 2 ∧
      16 * (r - 1) ≤ 6 * c * W_all ^ 4) ∧
    (Q_CDH ^ 2 * (r - 1) ≤ 6 * c * W_tot ^ 2 ∧
      r - 1 ≤ 6 * c * W_tot ^ 2) :=
  ECDLP.R1029.main c_op b Q_CDH C_CDH W_ora W_sub B W_tot c r
    num den N_cand C_SEA W_find W_all
    hcop hb hQ hC hora hB1 htot1 hCDH
    hnum hden hN hCsea hfind hB2 htot2 hR2 hB3 hsub3

