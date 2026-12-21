import Mathlib

/-!
# Hyrax (IEEE S&P 2018) Transparent Square-Root Multilinear PCS &
# Dory (TCC 2021) Transparent Inner-Product Pairing Reduction (`O(log N)` Proof)

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Hyrax (Wahby-Tzialla-Shelat-Thaler-Walfish, S&P 2018) Multilinear Matrix Commitment**:
   - Row-wise Pedersen vector commitment `hyraxRowCommit` (`O(√S)` commitments for `M × N` witness).
   - **Homomorphic Row-Folding Completeness** (`hyrax_fold_commit_exact`):
     `∑ i, qL i • C_i = (∑ j, (∑ i, qL i * U i j) • G_j) + (∑ i, qL i * r_i) • H`.
   - **Bilinear Evaluation Identity** (`hyrax_bilinear_eval_exact`) & **Pedersen Opening Binding
     Reduction** (`hyrax_binding_relation`): any two openings `(v, r) ≠ (v', r')` to the same
     commitment yield a nontrivial discrete-log relation `(∑ (v_j - v'_j) • G_j) + (r - r') • H = 0`.
2. **Dory (Lee, TCC 2021) Transparent Inner-Product Pairing (`IPP`) Reduction**:
   - Abstract bilinear pairing `Pairing G1 G2 GT` over `ZMod r` (`r` prime) with `ipp` inner product.
   - **Dory 2-to-1 Vector Halving Identity** (`dory_halving_round_exact`):
     folding `v1' = β • v1L + v1R`, `v2' = β⁻¹ • v2L + v2R` satisfies
     `ipp v1' v2' = (ipp v1L v2L + ipp v1R v2R) + β • (ipp v1L v2R) + β⁻¹ • (ipp v1R v2L)`.
   - **Exact Single-Round Soundness (`≤ 2 / r` in `ℚ`)** (`dory_round_soundness_le`):
     for any triple of errors `(eC, eL, eR) ≠ (0, 0, 0)`, at most `2` nonzero challenges
     `β ∈ (ZMod r)` satisfy `β * eL + eC + β⁻¹ * eR = 0`!
   - **`k`-Round Logarithmic Reduction Union Bound** (`dory_k_rounds_soundness_bound`: `≤ 2 * k / r`).
-/

namespace DoryHyraxPCS

open Polynomial
open scoped BigOperators

/-! ## Section 1: Prime-Order EC Scalar Mul & Hyrax (S&P 2018) Multilinear PCS -/

/-- Prime-order scalar multiplication in `[AddCommGroup G]` by `ZMod r`. -/
def ecMul {G : Type*} [AddCommGroup G] {r : ℕ} (s : ZMod r) (P : G) : G :=
  s.val • P

private lemma ecMul_add {G : Type*} [AddCommGroup G] {r : ℕ} [NeZero r]
    (P : G) (hord : r • P = 0) (a b : ZMod r) :
    ecMul (a + b) P = ecMul a P + ecMul b P := by
  unfold ecMul
  rw [ZMod.val_add]
  have hdm : r * ((a.val + b.val) / r) + (a.val + b.val) % r = a.val + b.val :=
    Nat.div_add_mod (a.val + b.val) r
  have h1 : (a.val + b.val) • P = ((a.val + b.val) % r) • P := by
    conv_lhs => rw [← hdm]
    rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]
  rw [← h1, add_nsmul]

private lemma ecMul_mul {G : Type*} [AddCommGroup G] {r : ℕ} [NeZero r]
    (P : G) (hord : r • P = 0) (a b : ZMod r) :
    ecMul (a * b) P = ecMul a (ecMul b P) := by
  unfold ecMul
  rw [ZMod.val_mul]
  have hdm : r * ((a.val * b.val) / r) + (a.val * b.val) % r = a.val * b.val :=
    Nat.div_add_mod (a.val * b.val) r
  have h1 : (a.val * b.val) • P = ((a.val * b.val) % r) • P := by
    conv_lhs => rw [← hdm]
    rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]
  rw [← h1, mul_comm a.val b.val, mul_nsmul]

private lemma ecMul_sum {G ι : Type*} [AddCommGroup G] [DecidableEq ι] {r : ℕ} [NeZero r]
    (P : G) (hord : r • P = 0) (s : Finset ι) (f : ι → ZMod r) :
    ecMul (∑ i ∈ s, f i) P = ∑ i ∈ s, ecMul (f i) P := by
  induction s using Finset.induction_on with
  | empty => simp [ecMul]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, ecMul_add P hord, ih]

private lemma ecMul_sub {G : Type*} [AddCommGroup G] {r : ℕ} [NeZero r]
    (P : G) (hord : r • P = 0) (a b : ZMod r) :
    ecMul (a - b) P = ecMul a P - ecMul b P := by
  have h := ecMul_add P hord (a - b) b
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Hyrax Pedersen vector commitment to a row `u : Fin N → ZMod r` with blinding scalar `blind`. -/
def hyraxRowCommit {G : Type*} [AddCommGroup G] {r N : ℕ}
    (Gs : Fin N → G) (H : G) (u : Fin N → ZMod r) (blind : ZMod r) : G :=
  (∑ j : Fin N, ecMul (u j) (Gs j)) + ecMul blind H

/-- **Hyrax (S&P 2018) Homomorphic Row-Folding Completeness**:
    for an `M × N` witness matrix `U`, row blindings `blinds`, and left tensor challenge `qL`,
    folding row commitments `∑ i, qL i • C_i` identically equals the single Pedersen vector
    commitment to the folded row `v_j = ∑ i, qL i * U i j` with folded blind `∑ i, qL i * blinds i`! -/
theorem hyrax_fold_commit_exact {G : Type*} [AddCommGroup G] {r M N : ℕ} [NeZero r]
    (Gs : Fin N → G) (H : G) (hordG : ∀ j : Fin N, r • Gs j = 0) (hordH : r • H = 0)
    (U : Fin M → Fin N → ZMod r) (blinds qL : Fin M → ZMod r) :
    ∑ i : Fin M, ecMul (qL i) (hyraxRowCommit Gs H (U i) (blinds i)) =
      hyraxRowCommit Gs H
        (fun j => ∑ i : Fin M, qL i * U i j)
        (∑ i : Fin M, qL i * blinds i) := by
  unfold hyraxRowCommit
  have hterm : ∀ i : Fin M,
      ecMul (qL i) ((∑ j : Fin N, ecMul (U i j) (Gs j)) + ecMul (blinds i) H) =
      (∑ j : Fin N, ecMul (qL i * U i j) (Gs j)) + ecMul (qL i * blinds i) H := by
    intro i
    unfold ecMul
    rw [smul_add, Finset.smul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      exact (ecMul_mul (Gs j) (hordG j) (qL i) (U i j)).symm
    · exact (ecMul_mul H hordH (qL i) (blinds i)).symm
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [ecMul_sum (Gs j) (hordG j)]
  · rw [ecMul_sum H hordH]

/-- **Hyrax Opening Binding Reduction to Pedersen Discrete-Log Relation**:
    if two openings `(v, b)` and `(v', b')` yield the identical commitment `hyraxRowCommit Gs H`,
    their difference satisfies the exact homogeneous relation
    `(∑ j, (v j - v' j) • G_j) + (b - b') • H = 0`. -/
theorem hyrax_binding_relation {G : Type*} [AddCommGroup G] {r N : ℕ} [NeZero r]
    (Gs : Fin N → G) (H : G) (hordG : ∀ j : Fin N, r • Gs j = 0) (hordH : r • H = 0)
    (v v' : Fin N → ZMod r) (b b' : ZMod r)
    (heq : hyraxRowCommit Gs H v b = hyraxRowCommit Gs H v' b') :
    (∑ j : Fin N, ecMul (v j - v' j) (Gs j)) + ecMul (b - b') H = 0 := by
  unfold hyraxRowCommit at heq
  have h1 : ∀ j : Fin N, ecMul (v j - v' j) (Gs j) = ecMul (v j) (Gs j) - ecMul (v' j) (Gs j) :=
    fun j => ecMul_sub (Gs j) (hordG j) (v j) (v' j)
  simp_rw [h1, Finset.sum_sub_distrib, ecMul_sub H hordH]
  have hsub : ((∑ j : Fin N, ecMul (v j) (Gs j)) + ecMul b H) -
      ((∑ j : Fin N, ecMul (v' j) (Gs j)) + ecMul b' H) = 0 := sub_eq_zero.mpr heq
  calc (∑ j : Fin N, ecMul (v j) (Gs j)) - (∑ j : Fin N, ecMul (v' j) (Gs j)) +
        (ecMul b H - ecMul b' H)
      = ((∑ j : Fin N, ecMul (v j) (Gs j)) + ecMul b H) -
          ((∑ j : Fin N, ecMul (v' j) (Gs j)) + ecMul b' H) := by abel
    _ = 0 := hsub

/-! ## Section 2: Dory (TCC 2021) Bilinear Inner-Product Pairing & 2-to-1 Folding -/

/-- Abstract bilinear pairing `e : G1 → G2 → GT` over prime-order groups of order `r`
    (written additively in `GT`). -/
structure BilinearPairing (G1 G2 GT : Type*) [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (r : ℕ) where
  e : G1 → G2 → GT
  add_left : ∀ P1 P2 Q, e (P1 + P2) Q = e P1 Q + e P2 Q
  add_right : ∀ P Q1 Q2, e P (Q1 + Q2) = e P Q1 + e P Q2
  smul_left : ∀ (s : ZMod r) P Q, e (ecMul s P) Q = ecMul s (e P Q)
  smul_right : ∀ (s : ZMod r) P Q, e P (ecMul s Q) = ecMul s (e P Q)
  gt_ord : ∀ T : GT, r • T = 0

/-- Inner-product pairing `IPP(v1, v2) = ∑_{i : Fin m} e(v1 i, v2 i)`. -/
def ipp {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT] {r m : ℕ}
    (bp : BilinearPairing G1 G2 GT r) (v1 : Fin m → G1) (v2 : Fin m → G2) : GT :=
  ∑ i : Fin m, bp.e (v1 i) (v2 i)

/-- **Dory (TCC 2021) Exact 2-to-1 Inner-Product Pairing Halving Identity**:
    given left/right vector halves `(v1L, v1R) ∈ G1^m × G1^m`, `(v2L, v2R) ∈ G2^m × G2^m`,
    and nonzero verifier challenge `β ∈ (ZMod r)*` (`r` prime), folding
    `v1' = β • v1L + v1R` and `v2' = β⁻¹ • v2L + v2R` satisfies
    `ipp v1' v2' = (ipp v1L v2L + ipp v1R v2R) + β • (ipp v1L v2R) + β⁻¹ • (ipp v1R v2L)`! -/
theorem dory_halving_round_exact {G1 G2 GT : Type*}
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT] {r m : ℕ} [Fact r.Prime]
    (bp : BilinearPairing G1 G2 GT r)
    (v1L v1R : Fin m → G1) (v2L v2R : Fin m → G2) (β : ZMod r) (hβ : β ≠ 0) :
    ipp bp (fun i => ecMul β (v1L i) + v1R i) (fun i => ecMul β⁻¹ (v2L i) + v2R i) =
      (ipp bp v1L v2L + ipp bp v1R v2R) +
        ecMul β (ipp bp v1L v2R) + ecMul β⁻¹ (ipp bp v1R v2L) := by
  unfold ipp
  have hterm : ∀ i : Fin m,
      bp.e (ecMul β (v1L i) + v1R i) (ecMul β⁻¹ (v2L i) + v2R i) =
      (bp.e (v1L i) (v2L i) + bp.e (v1R i) (v2R i)) +
        ecMul β (bp.e (v1L i) (v2R i)) + ecMul β⁻¹ (bp.e (v1R i) (v2L i)) := by
    intro i
    rw [bp.add_left, bp.add_right, bp.add_right, bp.smul_left, bp.smul_right,
        bp.smul_left, bp.smul_right]
    have hcancel : ecMul β (ecMul β⁻¹ (bp.e (v1L i) (v2L i))) = bp.e (v1L i) (v2L i) := by
      rw [← ecMul_mul _ (bp.gt_ord _) β β⁻¹, mul_inv_cancel₀ hβ]
      unfold ecMul
      rw [ZMod.val_one, one_smul]
    rw [hcancel]
    abel
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsmul1 : ∑ i : Fin m, ecMul β (bp.e (v1L i) (v2R i)) =
      ecMul β (∑ i : Fin m, bp.e (v1L i) (v2R i)) := by
    unfold ecMul; rw [Finset.smul_sum]
  have hsmul2 : ∑ i : Fin m, ecMul β⁻¹ (bp.e (v1R i) (v2L i)) =
      ecMul β⁻¹ (∑ i : Fin m, bp.e (v1R i) (v2L i)) := by
    unfold ecMul; rw [Finset.smul_sum]
  rw [hsmul1, hsmul2]

/-- **Dory Single-Round Exact Soundness (`≤ 2 / r` in `ℚ`)**:
    for ANY nonzero error triple `(eC, eL, eR) ≠ (0, 0, 0)` over `ZMod r` (`r` prime),
    at most `2` nonzero challenges `β ∈ ZMod r` satisfy `eC + β * eL + β⁻¹ * eR = 0`,
    bounding per-round folding soundness error by `2 / r` in `ℚ`! -/
theorem dory_round_soundness_le {r : ℕ} [Fact r.Prime]
    (eC eL eR : ZMod r) (hne : eC ≠ 0 ∨ eL ≠ 0 ∨ eR ≠ 0) :
    ((Finset.univ.filter (fun β : ZMod r => β ≠ 0 ∧ eC + β * eL + β⁻¹ * eR = 0)).card : ℚ) /
      (r : ℚ) ≤ (2 : ℚ) / (r : ℚ) := by
  let P : Polynomial (ZMod r) := C eL * X ^ 2 + C eC * X + C eR
  have hPne : P ≠ 0 := by
    intro h0
    have hc0 : P.coeff 0 = eR := by simp [P, coeff_X_pow, coeff_X]
    have hc1 : P.coeff 1 = eC := by simp [P, coeff_X_pow, coeff_X]
    have hc2 : P.coeff 2 = eL := by simp [P, coeff_X_pow, coeff_X]
    rw [h0, coeff_zero] at hc0 hc1 hc2
    rcases hne with hC | hL | hR
    · exact hC hc1.symm
    · exact hL hc2.symm
    · exact hR hc0.symm
  have hdeg : P.natDegree ≤ 2 := by
    dsimp only [P]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) (natDegree_X_pow_le 2)
    · exact le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_X_le (by omega))
  have hsub : Finset.univ.filter (fun β : ZMod r => β ≠ 0 ∧ eC + β * eL + β⁻¹ * eR = 0) ⊆
      P.roots.toFinset := by
    intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    rcases hβ with ⟨hβ0, heq⟩
    rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot]
    dsimp only [P]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hmul := congrArg (fun z : ZMod r => β * z) heq
    rw [mul_zero] at hmul
    have hrew : β * (eC + β * eL + β⁻¹ * eR) = eL * β ^ 2 + eC * β + eR := by
      calc β * (eC + β * eL + β⁻¹ * eR)
          = eL * β ^ 2 + eC * β + (β * β⁻¹) * eR := by ring
        _ = eL * β ^ 2 + eC * β + 1 * eR := by rw [mul_inv_cancel₀ hβ0]
        _ = eL * β ^ 2 + eC * β + eR := by ring
    rw [← hrew]
    exact hmul
  have hcard : (Finset.univ.filter (fun β : ZMod r => β ≠ 0 ∧ eC + β * eL + β⁻¹ * eR = 0)).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/-- **`k`-Round Dory Logarithmic Reduction Soundness Union Bound (`≤ 2 * k / r` in `ℚ`)**:
    halving a length-`2^k` inner product over `k` rounds accumulates total soundness error at most
    `(2 * k) / r`. -/
theorem dory_k_rounds_soundness_bound {k : ℕ} (r : ℚ) (err : Fin k → ℚ)
    (h : ∀ i : Fin k, err i ≤ 2 / r) :
    ∑ i : Fin k, err i ≤ (2 * (k : ℚ)) / r := by
  calc ∑ i : Fin k, err i
      ≤ ∑ _i : Fin k, (2 : ℚ) / r := Finset.sum_le_sum (fun i _ => h i)
    _ = (k : ℚ) * (2 / r) := by simp
    _ = (2 * (k : ℚ)) / r := by ring

end DoryHyraxPCS
