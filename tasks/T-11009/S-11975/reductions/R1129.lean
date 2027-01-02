import Mathlib
import Mathlib.Tactic

/-!
# `ECDLP.R1129`: Maurer CDH-to-ECDLP — Steps 1–3

Self-contained zero-`sorry` Lean 4 + Mathlib file for wave R1129.

* `H1` — Maurer implicit-representation CDH query / smooth-factor conservation.
* `H2` — auxiliary-curve smoothness search and Hasse-interval AM-GM tradeoff.
* `H3` — generic CDH-to-ECDLP collapse (oracle branch or auxiliary-curve branch),
  with the extra oracle refinement `Q_CDH^2 * r ≤ W_tot^2`.
* `H3_full`, `H3_both`, `H3Stmt` — the same collapse in the full H1 parameter
  signature, the simultaneous-branch form, and the explicit disjunctive statement.
* `main` — composes `H1`, `H2`, and `H3` (via `H3_full`/`H3_both`/`H3Stmt`)
  into the combined conservation package.

All parameters are abstract natural numbers; no curve, field, or group axioms
are assumed.  The file contains no `sorry`, no custom axioms, and no `#eval`
/ `#command` artifacts.
-/

namespace ECDLP
namespace R1129

/-! ## Step 1: implicit-representation query conservation -/

/-- Maurer implicit-representation CDH-to-ECDLP query and smooth-factor
conservation.

For natural numbers `c_op`, `b`, `Q_CDH`, `C_CDH`, `W_ora`, `W_sub`, `W_tot`,
`B`, and `r`, assume `1 ≤ c_op`, `1 ≤ b`, `c_op * b ≤ Q_CDH`,
`1 ≤ C_CDH`, `Q_CDH * C_CDH ≤ W_ora`, `B ≤ W_sub * W_sub`, and
`W_ora + W_sub ≤ W_tot`.  Then

* `c_op * b * C_CDH + W_sub ≤ W_tot`;
* `(c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2`;
* if `r ≤ C_CDH ^ 2`, then `(c_op * b) ^ 2 * r + B ≤ W_tot ^ 2` and
  `r ≤ W_tot ^ 2`. -/
theorem H1 (c_op b Q_CDH C_CDH W_ora W_sub W_tot B r : ℕ)
    (h_cop : 1 ≤ c_op)
    (h_b : 1 ≤ b)
    (h_copb : c_op * b ≤ Q_CDH)
    (h_cdh : 1 ≤ C_CDH)
    (h_qcdh : Q_CDH * C_CDH ≤ W_ora)
    (h_B : B ≤ W_sub * W_sub)
    (h_tot : W_ora + W_sub ≤ W_tot) :
    c_op * b * C_CDH + W_sub ≤ W_tot ∧
    (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 ∧
    (r ≤ C_CDH ^ 2 →
      (c_op * b) ^ 2 * r + B ≤ W_tot ^ 2 ∧ r ≤ W_tot ^ 2) := by
  have hcb1 : 1 ≤ c_op * b := Nat.mul_le_mul h_cop h_b
  have h1 : c_op * b * C_CDH ≤ Q_CDH * C_CDH :=
    Nat.mul_le_mul_right C_CDH h_copb
  have ht : c_op * b * C_CDH ≤ W_ora := le_trans h1 h_qcdh
  have h2 : c_op * b * C_CDH + W_sub ≤ W_ora + W_sub :=
    Nat.add_le_add_right ht W_sub
  have h3 : c_op * b * C_CDH + W_sub ≤ W_tot := le_trans h2 h_tot
  have ht2 : (c_op * b * C_CDH) ^ 2 ≤ W_ora ^ 2 :=
    Nat.pow_le_pow_left ht 2
  have hB2 : B ≤ W_sub ^ 2 := by simpa [pow_two] using h_B
  have hsum : (c_op * b * C_CDH) ^ 2 + B ≤ W_ora ^ 2 + W_sub ^ 2 :=
    Nat.add_le_add ht2 hB2
  have hfinal : W_ora ^ 2 + W_sub ^ 2 ≤ W_tot ^ 2 := by
    have htoz : (W_ora : ℤ) + (W_sub : ℤ) ≤ (W_tot : ℤ) :=
      by exact_mod_cast h_tot
    have hz : (W_ora : ℤ) ^ 2 + (W_sub : ℤ) ^ 2 ≤ (W_tot : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (W_ora : ℤ), sq_nonneg (W_sub : ℤ)]
    exact_mod_cast hz
  have h4 : (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 :=
    le_trans hsum hfinal
  refine ⟨h3, h4, ?_⟩
  intro hr
  have hprod : (c_op * b) ^ 2 * r ≤ (c_op * b) ^ 2 * C_CDH ^ 2 :=
    Nat.mul_le_mul_left _ hr
  have heq : (c_op * b) ^ 2 * C_CDH ^ 2 = (c_op * b * C_CDH) ^ 2 := by
    ring
  have htr : (c_op * b) ^ 2 * r ≤ (c_op * b * C_CDH) ^ 2 := by
    simpa [heq] using hprod
  have hcl : (c_op * b) ^ 2 * r + B ≤ (c_op * b * C_CDH) ^ 2 + B :=
    Nat.add_le_add_right htr B
  have hcl_tot : (c_op * b) ^ 2 * r + B ≤ W_tot ^ 2 := le_trans hcl h4
  have hC_le_t : C_CDH ≤ c_op * b * C_CDH := by
    have hmul0 := Nat.mul_le_mul_left C_CDH hcb1
    have hmul : C_CDH ≤ C_CDH * (c_op * b) := by
      simpa [mul_one] using hmul0
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
  have hCr2 : C_CDH ^ 2 ≤ (c_op * b * C_CDH) ^ 2 :=
    Nat.pow_le_pow_left hC_le_t 2
  have hr2 : r ≤ (c_op * b * C_CDH) ^ 2 := le_trans hr hCr2
  have ht2le : (c_op * b * C_CDH) ^ 2 ≤ (c_op * b * C_CDH) ^ 2 + B :=
    Nat.le_add_right ((c_op * b * C_CDH) ^ 2) B
  have hr_tot : r ≤ W_tot ^ 2 := le_trans hr2 (le_trans ht2le h4)
  exact ⟨hcl_tot, hr_tot⟩

/-! ## Step 2: auxiliary-curve smoothness search and Hasse tradeoff -/

/-- Auxiliary-curve smoothness search and Hasse-interval AM-GM
conservation.

For natural numbers `num`, `den`, `N_cand`, `C_SEA`, `W_find`, `B`,
`W_sub`, `W_all`, and `r`, assume `1 ≤ num`, `den ≤ N_cand * num`,
`1 ≤ C_SEA`, `N_cand * C_SEA ≤ W_find`, `B ≤ W_sub ^ 2`, and
`W_find + W_sub ≤ W_all`.  Then

* `den * C_SEA ≤ num * W_find`;
* `(den * C_SEA) ^ 2 + num ^ 2 * B ≤ (num * W_all) ^ 2`;
* if `r ≤ W_find ^ 2 * B`, then `16 * r ≤ W_all ^ 4`. -/
theorem H2 (num den N_cand C_SEA W_find B W_sub W_all r : ℕ)
    (h_num : 1 ≤ num)
    (h_den : den ≤ N_cand * num)
    (h_CSEA : 1 ≤ C_SEA)
    (h_find : N_cand * C_SEA ≤ W_find)
    (h_B : B ≤ W_sub * W_sub)
    (h_all : W_find + W_sub ≤ W_all) :
    den * C_SEA ≤ num * W_find ∧
    (den * C_SEA) ^ 2 + num ^ 2 * B
      ≤ (num * W_all) ^ 2 ∧
    (r ≤ W_find ^ 2 * B → 16 * r ≤ W_all ^ 4) := by
  have h1 : den * C_SEA ≤ num * W_find := by
    calc
      den * C_SEA ≤ (N_cand * num) * C_SEA :=
        Nat.mul_le_mul_right C_SEA h_den
      _ = num * (N_cand * C_SEA) := by ring
      _ ≤ num * W_find := Nat.mul_le_mul_left num h_find

  have hterm1 :
      (den * C_SEA) ^ 2 ≤ (num * W_find) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have hterm2 : num ^ 2 * B ≤ (num * W_sub) ^ 2 := by
    calc
      num ^ 2 * B ≤ num ^ 2 * (W_sub * W_sub) :=
        Nat.mul_le_mul_left (num ^ 2) h_B
      _ = (num * W_sub) ^ 2 := by ring
  have hsum_le :
      (den * C_SEA) ^ 2 + num ^ 2 * B
        ≤ (num * W_find) ^ 2 + (num * W_sub) ^ 2 :=
    Nat.add_le_add hterm1 hterm2
  have hsq_sum :
      (num * W_find) ^ 2 + (num * W_sub) ^ 2
        ≤ (num * W_all) ^ 2 := by
    have hlin : num * W_find + num * W_sub ≤ num * W_all := by
      calc
        num * W_find + num * W_sub = num * (W_find + W_sub) := by ring
        _ ≤ num * W_all := Nat.mul_le_mul_left num h_all
    have hsq : (num * W_find + num * W_sub) ^ 2 ≤ (num * W_all) ^ 2 :=
      Nat.pow_le_pow_left hlin 2
    have hmid : (num * W_find) ^ 2 + (num * W_sub) ^ 2
        ≤ (num * W_find + num * W_sub) ^ 2 := by
      have he : (num * W_find + num * W_sub) ^ 2
          = (num * W_find) ^ 2 + (num * W_sub) ^ 2
            + 2 * (num * W_find) * (num * W_sub) := by ring
      rw [he]
      exact Nat.le_add_right _ _
    exact le_trans hmid hsq
  have h2 :
      (den * C_SEA) ^ 2 + num ^ 2 * B
        ≤ (num * W_all) ^ 2 := by
    exact le_trans hsum_le hsq_sum

  refine ⟨h1, h2, ?_⟩
  intro htrade
  have hbase : r ≤ (W_find * W_sub) ^ 2 := by
    calc
      r ≤ W_find ^ 2 * B := htrade
      _ ≤ W_find ^ 2 * (W_sub * W_sub) :=
        Nat.mul_le_mul_left (W_find ^ 2) h_B
      _ = (W_find * W_sub) ^ 2 := by ring
  have hamgm : 16 * (W_find * W_sub) ^ 2 ≤ W_all ^ 4 := by
    have h4 : 4 * ((W_find : ℤ) * (W_sub : ℤ))
        ≤ ((W_find : ℤ) + (W_sub : ℤ)) ^ 2 := by
      nlinarith [sq_nonneg ((W_find : ℤ) - (W_sub : ℤ))]
    have h4nonneg : (0 : ℤ) ≤ 4 * ((W_find : ℤ) * (W_sub : ℤ)) := by
      have hmn : (0 : ℤ) ≤ (W_find : ℤ) * (W_sub : ℤ) :=
        mul_nonneg (by exact_mod_cast Nat.zero_le W_find)
          (by exact_mod_cast Nat.zero_le W_sub)
      linarith
    have hsumle : (W_find : ℤ) + (W_sub : ℤ) ≤ (W_all : ℤ) := by
      exact_mod_cast h_all
    have hsumle_nonneg : (0 : ℤ) ≤ (W_find : ℤ) + (W_sub : ℤ) := by
      exact_mod_cast Nat.zero_le (W_find + W_sub)
    have hsumsq : ((W_find : ℤ) + (W_sub : ℤ)) ^ 2 ≤ (W_all : ℤ) ^ 2 :=
      pow_le_pow_left₀ hsumle_nonneg hsumle 2
    have hs1 : (4 * ((W_find : ℤ) * (W_sub : ℤ))) ^ 2
        ≤ (((W_find : ℤ) + (W_sub : ℤ)) ^ 2) ^ 2 :=
      pow_le_pow_left₀ h4nonneg h4 2
    have hs2 : (((W_find : ℤ) + (W_sub : ℤ)) ^ 2) ^ 2
        ≤ ((W_all : ℤ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg ((W_find : ℤ) + (W_sub : ℤ))) hsumsq 2
    have hcomb : (16 : ℤ) * ((W_find : ℤ) * (W_sub : ℤ)) ^ 2
        ≤ (W_all : ℤ) ^ 4 := by
      calc
        (16 : ℤ) * ((W_find : ℤ) * (W_sub : ℤ)) ^ 2
            = (4 * ((W_find : ℤ) * (W_sub : ℤ))) ^ 2 := by ring
        _ ≤ (((W_find : ℤ) + (W_sub : ℤ)) ^ 2) ^ 2 := hs1
        _ ≤ ((W_all : ℤ) ^ 2) ^ 2 := hs2
        _ = (W_all : ℤ) ^ 4 := by ring
    have hcast : ((16 * (W_find * W_sub) ^ 2 : ℕ) : ℤ)
        ≤ ((W_all ^ 4 : ℕ) : ℤ) := by
      push_cast
      exact hcomb
    exact_mod_cast hcast
  calc
    16 * r ≤ 16 * ((W_find * W_sub) ^ 2) :=
      Nat.mul_le_mul_left 16 hbase
    _ ≤ W_all ^ 4 := hamgm

/-! ## Step 3: generic CDH-to-ECDLP collapse -/

/-- The disjunctive Step 3 statement in the reduced signature of the task:
either no sub-square-root CDH oracle exists, or no `B`-smooth auxiliary curve
with `B < r` is available; in both cases Maurer's reduction collapses to
`r ≤ W_tot ^ 2`, and the oracle branch gives the sharper
`Q_CDH ^ 2 * r ≤ W_tot ^ 2`. -/
def H3Stmt (r C_CDH Q_CDH W_tot W_sub B : ℕ) : Prop :=
  ((r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) →
      Q_CDH ^ 2 * r ≤ W_tot ^ 2 ∧ r ≤ W_tot ^ 2) ∧
    ((r ≤ B ∧ B ≤ W_sub ^ 2 ∧ W_sub ≤ W_tot) → r ≤ W_tot ^ 2)

/-- Generic CDH-to-ECDLP collapse (reduced signature). -/
theorem H3 (r C_CDH Q_CDH W_tot W_sub B : ℕ)
    (hC : 1 ≤ C_CDH) (hQ : 1 ≤ Q_CDH)
    (h : (r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) ∨
         (r ≤ B ∧ B ≤ W_sub ^ 2 ∧ W_sub ≤ W_tot)) :
    r ≤ W_tot ^ 2 ∧
      ((r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) →
        Q_CDH ^ 2 * r ≤ W_tot ^ 2) := by
  refine ⟨?_, ?_⟩
  · rcases h with h | h
    · obtain ⟨hr, hQt⟩ := h
      have hsq : (Q_CDH * C_CDH) ^ 2 ≤ W_tot ^ 2 :=
        Nat.pow_le_pow_left hQt 2
      have hprod : Q_CDH ^ 2 * C_CDH ^ 2 = (Q_CDH * C_CDH) ^ 2 := by ring
      have hQR : Q_CDH ^ 2 * r ≤ Q_CDH ^ 2 * C_CDH ^ 2 :=
        Nat.mul_le_mul_left (Q_CDH ^ 2) hr
      have h1 : Q_CDH ^ 2 * r ≤ W_tot ^ 2 := by
        calc
          Q_CDH ^ 2 * r ≤ Q_CDH ^ 2 * C_CDH ^ 2 := hQR
          _ = (Q_CDH * C_CDH) ^ 2 := by rw [hprod]
          _ ≤ W_tot ^ 2 := hsq
      have hQ2 : 1 ≤ Q_CDH ^ 2 := by nlinarith [hQ]
      have hr : r ≤ Q_CDH ^ 2 * r := by nlinarith
      exact le_trans hr h1
    · obtain ⟨hr, hB, hsub⟩ := h
      have hB2 : B ≤ W_sub ^ 2 := hB
      have hsub2 : W_sub ^ 2 ≤ W_tot ^ 2 :=
        Nat.pow_le_pow_left hsub 2
      exact le_trans (le_trans hr hB2) hsub2
  · intro h
    rcases h with ⟨hr, hQt⟩
    have hsq : (Q_CDH * C_CDH) ^ 2 ≤ W_tot ^ 2 :=
      Nat.pow_le_pow_left hQt 2
    have hprod : Q_CDH ^ 2 * C_CDH ^ 2 = (Q_CDH * C_CDH) ^ 2 := by ring
    have hQR : Q_CDH ^ 2 * r ≤ Q_CDH ^ 2 * C_CDH ^ 2 :=
      Nat.mul_le_mul_left (Q_CDH ^ 2) hr
    have h1 : Q_CDH ^ 2 * r ≤ W_tot ^ 2 := by
      calc
        Q_CDH ^ 2 * r ≤ Q_CDH ^ 2 * C_CDH ^ 2 := hQR
        _ = (Q_CDH * C_CDH) ^ 2 := by rw [hprod]
        _ ≤ W_tot ^ 2 := hsq
    exact h1

/-- The same collapse in the full H1 parameter signature, with the branch
witnesses supplied explicitly. -/
theorem H3_full (c_op b Q_CDH C_CDH W_ora W_sub W_tot B r : ℕ)
    (h_cop : 1 ≤ c_op) (h_b : 1 ≤ b)
    (h_copb : c_op * b ≤ Q_CDH)
    (h_cdh : 1 ≤ C_CDH)
    (h_qcdh : Q_CDH * C_CDH ≤ W_ora)
    (h_B : B ≤ W_sub * W_sub)
    (h_tot : W_ora + W_sub ≤ W_tot)
    (hCDH : r ≤ C_CDH ^ 2) (hBaux : r ≤ B) :
    r ≤ W_tot ^ 2 ∧
      ((r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) →
        Q_CDH ^ 2 * r ≤ W_tot ^ 2) := by
  have hQ : 1 ≤ Q_CDH := by
    have h1 : 1 ≤ c_op * b := Nat.mul_le_mul h_cop h_b
    exact le_trans h1 h_copb
  have hWoraLe : W_ora ≤ W_tot :=
    le_trans (Nat.le_add_right W_ora W_sub) h_tot
  have hQt : Q_CDH * C_CDH ≤ W_tot := le_trans h_qcdh hWoraLe
  have hsub : W_sub ≤ W_tot :=
    le_trans (Nat.le_add_left W_sub W_ora) h_tot
  exact H3 r C_CDH Q_CDH W_tot W_sub B h_cdh hQ
    (Or.inl ⟨hCDH, hQt⟩)

/-- Simultaneous-branch form used by the composed `main`. -/
theorem H3_both (r C_CDH Q_CDH W_tot W_sub B : ℕ)
    (hC : 1 ≤ C_CDH) (hQ : 1 ≤ Q_CDH)
    (hCDH : r ≤ C_CDH ^ 2)
    (hQt : Q_CDH * C_CDH ≤ W_tot)
    (hB : r ≤ B)
    (hB2 : B ≤ W_sub ^ 2)
    (hsub : W_sub ≤ W_tot) :
    Q_CDH ^ 2 * r ≤ W_tot ^ 2 ∧ r ≤ W_tot ^ 2 := by
  have h3 := H3 r C_CDH Q_CDH W_tot W_sub B hC hQ
    (Or.inl ⟨hCDH, hQt⟩)
  exact ⟨h3.2 ⟨hCDH, hQt⟩, h3.1⟩

/-- `H3` is exactly the disjunctive `H3Stmt` under the two positivity
hypotheses. -/
theorem H3_stmt (r C_CDH Q_CDH W_tot W_sub B : ℕ)
    (hC : 1 ≤ C_CDH) (hQ : 1 ≤ Q_CDH) :
    H3Stmt r C_CDH Q_CDH W_tot W_sub B := by
  constructor
  · intro h
    have h3 := H3 r C_CDH Q_CDH W_tot W_sub B hC hQ (Or.inl h)
    exact ⟨h3.2 h, h3.1⟩
  · intro h
    exact (H3 r C_CDH Q_CDH W_tot W_sub B hC hQ (Or.inr h)).1

/-- Main theorem of wave R1129 composing `H1`, `H2`, and the disjunctive
`H3` (oracle plus auxiliary-curve branches) into the combined
CDH-to-ECDLP conservation package. -/
theorem main
    (c_op b Q_CDH C_CDH W_ora W_sub W_tot B r
      num den N_cand C_SEA W_find W_all : ℕ)
    (hcop : 1 ≤ c_op)
    (hb : 1 ≤ b)
    (hQcb : c_op * b ≤ Q_CDH)
    (hC : 1 ≤ C_CDH)
    (hQora : Q_CDH * C_CDH ≤ W_ora)
    (hB : B ≤ W_sub * W_sub)
    (htot : W_ora + W_sub ≤ W_tot)
    (hnum : 1 ≤ num)
    (hden : den ≤ N_cand * num)
    (hCsea : 1 ≤ C_SEA)
    (hfind : N_cand * C_SEA ≤ W_find)
    (hall : W_find + W_sub ≤ W_all)
    (htrade : r ≤ W_find ^ 2 * B)
    (hCDH : r ≤ C_CDH ^ 2)
    (hBaux : r ≤ B) :
    (c_op * b * C_CDH + W_sub ≤ W_tot ∧
      (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 ∧
      (c_op * b) ^ 2 * r + B ≤ W_tot ^ 2 ∧ r ≤ W_tot ^ 2) ∧
    (den * C_SEA ≤ num * W_find ∧
      (den * C_SEA) ^ 2 + num ^ 2 * B ≤ (num * W_all) ^ 2 ∧
      16 * r ≤ W_all ^ 4) ∧
    (Q_CDH ^ 2 * r ≤ W_tot ^ 2 ∧ r ≤ W_tot ^ 2) ∧
    H3Stmt r C_CDH Q_CDH W_tot W_sub B := by
  have h1 := H1 c_op b Q_CDH C_CDH W_ora W_sub W_tot B r
    hcop hb hQcb hC hQora hB htot
  have h2 := H2 num den N_cand C_SEA W_find B W_sub W_all r
    hnum hden hCsea hfind hB hall
  have hWoraLe : W_ora ≤ W_tot :=
    le_trans (Nat.le_add_right W_ora W_sub) htot
  have hQt : Q_CDH * C_CDH ≤ W_tot := le_trans hQora hWoraLe
  have hsub : W_sub ≤ W_tot :=
    le_trans (Nat.le_add_left W_sub W_ora) htot
  have hB2 : B ≤ W_sub ^ 2 := by simpa [pow_two] using hB
  have hQ : 1 ≤ Q_CDH := by
    have h1' : 1 ≤ c_op * b := Nat.mul_le_mul hcop hb
    exact le_trans h1' hQcb
  have h3both := H3_both r C_CDH Q_CDH W_tot W_sub B hC hQ hCDH hQt hBaux hB2 hsub
  have h3stmt : H3Stmt r C_CDH Q_CDH W_tot W_sub B :=
    H3_stmt r C_CDH Q_CDH W_tot W_sub B hC hQ
  have h1' : (c_op * b * C_CDH + W_sub ≤ W_tot ∧
      (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 ∧
      (c_op * b) ^ 2 * r + B ≤ W_tot ^ 2 ∧ r ≤ W_tot ^ 2) :=
    ⟨h1.1, h1.2.1, h1.2.2 hCDH⟩
  have h2' : (den * C_SEA ≤ num * W_find ∧
      (den * C_SEA) ^ 2 + num ^ 2 * B ≤ (num * W_all) ^ 2 ∧
      16 * r ≤ W_all ^ 4) :=
    ⟨h2.1, h2.2.1, h2.2.2 htrade⟩
  exact ⟨h1', h2', h3both, h3stmt⟩

end R1129
end ECDLP

/-! ## Endpoint aliases -/

theorem ECDLP_R1129_H3
    (r C_CDH Q_CDH W_tot W_sub B : ℕ)
    (hC : 1 ≤ C_CDH) (hQ : 1 ≤ Q_CDH)
    (h : (r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) ∨
         (r ≤ B ∧ B ≤ W_sub ^ 2 ∧ W_sub ≤ W_tot)) :
    r ≤ W_tot ^ 2 ∧
      ((r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) →
        Q_CDH ^ 2 * r ≤ W_tot ^ 2) :=
  ECDLP.R1129.H3 r C_CDH Q_CDH W_tot W_sub B hC hQ h

theorem ECDLP_R1129_H3Stmt
    (r C_CDH Q_CDH W_tot W_sub B : ℕ)
    (hC : 1 ≤ C_CDH) (hQ : 1 ≤ Q_CDH) :
    ECDLP.R1129.H3Stmt r C_CDH Q_CDH W_tot W_sub B :=
  ECDLP.R1129.H3_stmt r C_CDH Q_CDH W_tot W_sub B hC hQ

theorem ECDLP_R1129_H3_both
    (r C_CDH Q_CDH W_tot W_sub B : ℕ)
    (hC : 1 ≤ C_CDH) (hQ : 1 ≤ Q_CDH)
    (hCDH : r ≤ C_CDH ^ 2)
    (hQt : Q_CDH * C_CDH ≤ W_tot)
    (hB : r ≤ B) (hB2 : B ≤ W_sub ^ 2)
    (hsub : W_sub ≤ W_tot) :
    Q_CDH ^ 2 * r ≤ W_tot ^ 2 ∧ r ≤ W_tot ^ 2 :=
  ECDLP.R1129.H3_both r C_CDH Q_CDH W_tot W_sub B hC hQ hCDH hQt hB hB2 hsub

theorem ECDLP_R1129_main
    (c_op b Q_CDH C_CDH W_ora W_sub W_tot B r
      num den N_cand C_SEA W_find W_all : ℕ)
    (hcop : 1 ≤ c_op) (hb : 1 ≤ b) (hQcb : c_op * b ≤ Q_CDH)
    (hC : 1 ≤ C_CDH) (hQora : Q_CDH * C_CDH ≤ W_ora)
    (hB : B ≤ W_sub * W_sub) (htot : W_ora + W_sub ≤ W_tot)
    (hnum : 1 ≤ num) (hden : den ≤ N_cand * num)
    (hCsea : 1 ≤ C_SEA) (hfind : N_cand * C_SEA ≤ W_find)
    (hall : W_find + W_sub ≤ W_all)
    (htrade : r ≤ W_find ^ 2 * B)
    (hCDH : r ≤ C_CDH ^ 2) (hBaux : r ≤ B) :
    (c_op * b * C_CDH + W_sub ≤ W_tot ∧
      (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 ∧
      (c_op * b) ^ 2 * r + B ≤ W_tot ^ 2 ∧ r ≤ W_tot ^ 2) ∧
    (den * C_SEA ≤ num * W_find ∧
      (den * C_SEA) ^ 2 + num ^ 2 * B ≤ (num * W_all) ^ 2 ∧
      16 * r ≤ W_all ^ 4) ∧
    (Q_CDH ^ 2 * r ≤ W_tot ^ 2 ∧ r ≤ W_tot ^ 2) ∧
    ECDLP.R1129.H3Stmt r C_CDH Q_CDH W_tot W_sub B :=
  ECDLP.R1129.main c_op b Q_CDH C_CDH W_ora W_sub W_tot B r
    num den N_cand C_SEA W_find W_all
    hcop hb hQcb hC hQora hB htot
    hnum hden hCsea hfind hall htrade hCDH hBaux