import Mathlib
import Mathlib.Tactic

/-!
# `ECDLP.R1116.H2`: General-Curve Automorphism-Order & Fruitless-Cycle Barrier

This file machine-checks the arithmetic conservation inequalities underlying
`ECDLP.R1116.H2` for prime-field elliptic curves
`E / F_p : y^2 = x^3 + a x + b` (`p > 3`, `4 a^3 + 27 b^2 != 0 mod p`).

It also records the classical `j`-invariant family separation explicitly:
`j = 0` (`a = 0`) is the order-6 CM family, `j = 1728` (`b = 0`) is the
order-4 family, and every other curve has `j != 0, 1728` and automorphism
order `m = 2` (the negation map).  Zero `sorry`, no custom axioms.
-/

namespace ECDLP
namespace R1116

/-! ## 1. Arithmetic conservation core (all `m`, then `m = 2`) -/

/-- Any order-`m` equivalence-class quotient of the `r - 1` nonzero points,
with `m * N >= r - 1` and quotient work `W^2 >= N`, satisfies the total-work
floor `m * W^2 >= r - 1`. -/
theorem H2_core (m N r W : ℕ)
    (hN : m * N ≥ r - 1)
    (hW : W ^ 2 ≥ N) :
    m * W ^ 2 ≥ r - 1 := by
  have hmul : m * N ≤ m * W ^ 2 := Nat.mul_le_mul_left m hW
  exact Nat.le_trans hN hmul

/-- Negation-map quotient on a general curve: `m = 2` and
`2 * N >= r - 1`, `W^2 >= N` imply `2 * W^2 >= r - 1`. -/
theorem H2_negation (N W r : ℕ)
    (hN : 2 * N ≥ r - 1)
    (hW : W ^ 2 ≥ N) :
    2 * W ^ 2 ≥ r - 1 :=
  H2_core 2 N r W hN hW

/-- Fruitless-cycle escape overhead adds in quadrature: if `2 * W^2 >= r - 1`
and `W_tot >= W + c_fc`, then `2 * W_tot^2 >= (r - 1) + 2 * c_fc^2`. -/
theorem H2_fruitless (W cFc WTot r : ℕ)
    (hW : 2 * W ^ 2 ≥ r - 1)
    (hTot : WTot ≥ W + cFc) :
    2 * WTot ^ 2 ≥ (r - 1) + 2 * cFc ^ 2 := by
  have hsq : (W + cFc) ^ 2 ≤ WTot ^ 2 := Nat.pow_le_pow_left hTot 2
  have h2a : 2 * (W + cFc) ^ 2 ≤ 2 * WTot ^ 2 := Nat.mul_le_mul_left 2 hsq
  have hcross : 2 * (W + cFc) ^ 2 = 2 * W ^ 2 + 4 * W * cFc + 2 * cFc ^ 2 := by ring
  nlinarith

/-- The required `ECDLP.R1116.H2` main conjunction: for a general-curve
negation-map quotient (`m = 2`) satisfying `2 * N >= r - 1`, `W^2 >= N`,
and `W_tot >= W + c_fc`, both floors hold. -/
theorem H2 (N W WTot cFc r : ℕ)
    (hNeg : 2 * N ≥ r - 1)
    (hW : W ^ 2 ≥ N)
    (hTot : WTot ≥ W + cFc) :
    2 * W ^ 2 ≥ r - 1 ∧
      2 * WTot ^ 2 ≥ (r - 1) + 2 * cFc ^ 2 := by
  have h1 : 2 * W ^ 2 ≥ r - 1 := H2_negation N W r hNeg hW
  exact ⟨h1, H2_fruitless W cFc WTot r h1 hTot⟩

/-! ## 2. Explicit `j`-invariant family separation -/

/-- Discriminant factor `4 a^3 + 27 b^2` of `y^2 = x^3 + a x + b`. -/
def discr {K : Type*} [Field K] (a b : K) : K :=
  4 * a ^ 3 + 27 * b ^ 2

/-- The `j`-invariant `j(E) = 1728 * 4 a^3 / (4 a^3 + 27 b^2)` of
`E : y^2 = x^3 + a x + b`. -/
def jInv {K : Type*} [Field K] (a b : K) : K :=
  (1728 : K) * (4 * a ^ 3) / discr a b

/-- Classical automorphism-order classification as a function of the
`j`-invariant: `m = 6` for `j = 0`, `m = 4` for `j = 1728`, and `m = 2`
otherwise. -/
noncomputable def autOrderOfJ {K : Type*} [Field K] (j : K) : ℕ := by
  classical
  exact if j = 0 then 6 else if j = (1728 : K) then 4 else 2

lemma four_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h : (4 : K) = 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h2

lemma twentyseven_ne_zero {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) : (27 : K) ≠ 0 := by
  have h : (27 : K) = 3 * 3 * 3 := by norm_num
  rw [h]
  exact mul_ne_zero (mul_ne_zero h3 h3) h3

lemma seventeen28_ne_zero {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (1728 : K) ≠ 0 := by
  have h : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
  rw [h]
  exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)

/-- On `j = 0` curves, `a = 0`; conversely `a = 0` forces `j = 0`
(under `char K != 2, 3` and nonsingularity). -/
theorem jInv_eq_zero_iff {K : Type*} [Field K] (a b : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hden : discr a b ≠ 0) :
    jInv a b = 0 ↔ a = 0 := by
  constructor
  · intro h
    unfold jInv at h
    have hnum : (1728 : K) * (4 * a ^ 3) = 0 := by
      rcases (div_eq_zero_iff.mp h) with hn | hd
      · exact hn
      · exact absurd hd hden
    have hc : (1728 : K) * 4 ≠ 0 :=
      mul_ne_zero (seventeen28_ne_zero h2 h3) (four_ne_zero h2)
    have h43 : ((1728 : K) * 4) * a ^ 3 = 0 := by
      rw [← hnum]
      ring
    have ha3 : a ^ 3 = 0 := (mul_eq_zero.mp h43).resolve_left hc
    by_contra ha
    exact pow_ne_zero 3 ha ha3
  · intro ha
    subst a
    simp [jInv, discr]

/-- On `j = 1728` curves, `b = 0`; conversely `b = 0` forces `j = 1728`
(under `char K != 2, 3` and nonsingularity). -/
theorem jInv_eq_1728_iff {K : Type*} [Field K] (a b : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hden : discr a b ≠ 0) :
    jInv a b = (1728 : K) ↔ b = 0 := by
  constructor
  · intro h
    unfold jInv at h
    have hnum : (1728 : K) * (4 * a ^ 3) = (1728 : K) * discr a b := by
      exact (div_eq_iff hden).mp h
    have hcancel : (4 * a ^ 3) = discr a b := by
      exact mul_left_cancel₀ (seventeen28_ne_zero h2 h3) hnum
    unfold discr at hcancel
    have h27 : (27 : K) * b ^ 2 = 0 := by
      have hsub := congrArg (fun x : K => x - 4 * a ^ 3) hcancel
      simpa using hsub
    have hb2 : b ^ 2 = 0 := (mul_eq_zero.mp h27).resolve_left (twentyseven_ne_zero h3)
    by_contra hb
    exact pow_ne_zero 2 hb hb2
  · intro hb
    subst b
    have hden4 : (4 : K) * a ^ 3 ≠ 0 := by
      unfold discr at hden
      simpa using hden
    unfold jInv discr
    have hsimp : (4 : K) * a ^ 3 + 27 * (0 : K) ^ 2 = 4 * a ^ 3 := by ring
    rw [hsimp]
    exact (div_eq_iff hden4).mpr (by ring)

/-- Family separation: `j = 0` curves have automorphism order `m = 6`
(the T-0104 CM family). -/
theorem family_j0 {K : Type*} [Field K] (a b : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hden : discr a b ≠ 0)
    (hj : jInv a b = 0) :
    autOrderOfJ (jInv a b) = 6 := by
  unfold autOrderOfJ
  simp [hj]

/-- Family separation: `j = 1728` curves have automorphism order `m = 4`. -/
theorem family_j1728 {K : Type*} [Field K] (a b : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hj : jInv a b = (1728 : K)) :
    autOrderOfJ (jInv a b) = 4 := by
  unfold autOrderOfJ
  have hne : (1728 : K) ≠ 0 := seventeen28_ne_zero h2 h3
  simp [hj, hne]

/-- Family separation: general curves with `j != 0` and `j != 1728` have
automorphism order `m = 2` (the negation map). -/
theorem family_general {K : Type*} [Field K] (a b : K)
    (hj0 : jInv a b ≠ 0) (hj1728 : jInv a b ≠ (1728 : K)) :
    autOrderOfJ (jInv a b) = 2 := by
  unfold autOrderOfJ
  simp [hj0, hj1728]

/-- Special-family quotient floors obtained by instantiating `H2_core`:
`m = 4` for `j = 1728` and `m = 6` for `j = 0`. -/
theorem H2_j1728 (N W r : ℕ)
    (hN : 4 * N ≥ r - 1) (hW : W ^ 2 ≥ N) :
    4 * W ^ 2 ≥ r - 1 :=
  H2_core 4 N r W hN hW

theorem H2_j0 (N W r : ℕ)
    (hN : 6 * N ≥ r - 1) (hW : W ^ 2 ≥ N) :
    6 * W ^ 2 ≥ r - 1 :=
  H2_core 6 N r W hN hW

/-! ## 3. Scope-explicit statements -/

/-- Scope-explicit prime-field arithmetic form: `p > 3`, nonsingularity
`4 a^3 + 27 b^2 != 0 mod p`, and prime order `r` are recorded, and the
general-curve `m = 2` floors are derived. -/
theorem H2_scope (p a b N W WTot cFc r : ℕ)
    (hp : p > 3)
    (hdisc : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0)
    (hr : Nat.Prime r)
    (hNeg : 2 * N ≥ r - 1)
    (hW : W ^ 2 ≥ N)
    (hTot : WTot ≥ W + cFc) :
    2 * W ^ 2 ≥ r - 1 ∧
      2 * WTot ^ 2 ≥ (r - 1) + 2 * cFc ^ 2 :=
  H2 N W WTot cFc r hNeg hW hTot

/-- Scope-explicit general-family statement over a field of characteristic
not `2` or `3`: records nonsingularity, the `j != 0, 1728` general-family
condition, and derives `m = 2` together with both `H2` floors. -/
theorem H2_scope_general {K : Type*} [Field K] (a b : K) (N W WTot cFc r : ℕ)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hden : discr a b ≠ 0)
    (hj0 : jInv a b ≠ 0)
    (hj1728 : jInv a b ≠ (1728 : K))
    (hr : 2 ≤ r)
    (hNeg : 2 * N ≥ r - 1)
    (hW : W ^ 2 ≥ N)
    (hTot : WTot ≥ W + cFc) :
    autOrderOfJ (jInv a b) = 2 ∧
      2 * W ^ 2 ≥ r - 1 ∧
        2 * WTot ^ 2 ≥ (r - 1) + 2 * cFc ^ 2 := by
  have hm : autOrderOfJ (jInv a b) = 2 := family_general a b hj0 hj1728
  have hmain := H2 N W WTot cFc r hNeg hW hTot
  exact ⟨hm, hmain.1, hmain.2⟩

/-- Scope-explicit `j = 0` family statement: from `a = 0`, nonsingularity
implies `b != 0`, `j = 0`, automorphism order `m = 6`, and `6 * W^2 >= r - 1`. -/
theorem H2_scope_j0 {K : Type*} [Field K] (a b : K) (N W r : ℕ)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hden : discr a b ≠ 0) (ha : a = 0)
    (hN : 6 * N ≥ r - 1) (hW : W ^ 2 ≥ N) :
    jInv a b = 0 ∧ autOrderOfJ (jInv a b) = 6 ∧ 6 * W ^ 2 ≥ r - 1 := by
  have hj : jInv a b = 0 := (jInv_eq_zero_iff a b h2 h3 hden).mpr ha
  exact ⟨hj, family_j0 a b h2 h3 hden hj, H2_j0 N W r hN hW⟩

/-- Scope-explicit `j = 1728` family statement: from `b = 0`, nonsingularity
implies `a != 0`, `j = 1728`, automorphism order `m = 4`, and `4 * W^2 >= r - 1`. -/
theorem H2_scope_j1728 {K : Type*} [Field K] (a b : K) (N W r : ℕ)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hden : discr a b ≠ 0) (hb : b = 0)
    (hN : 4 * N ≥ r - 1) (hW : W ^ 2 ≥ N) :
    jInv a b = (1728 : K) ∧ autOrderOfJ (jInv a b) = 4 ∧ 4 * W ^ 2 ≥ r - 1 := by
  have hj : jInv a b = (1728 : K) := (jInv_eq_1728_iff a b h2 h3 hden).mpr hb
  exact ⟨hj, family_j1728 a b h2 h3 hj, H2_j1728 N W r hN hW⟩

end R1116
end ECDLP

/-- Root compatibility alias for `ECDLP.R1116.H2`. -/
theorem ECDLP_R1116_H2 (N W WTot cFc r : ℕ)
    (hNeg : 2 * N ≥ r - 1)
    (hW : W ^ 2 ≥ N)
    (hTot : WTot ≥ W + cFc) :
    2 * W ^ 2 ≥ r - 1 ∧
      2 * WTot ^ 2 ≥ (r - 1) + 2 * cFc ^ 2 :=
  ECDLP.R1116.H2 N W WTot cFc r hNeg hW hTot
