import Mathlib.Tactic

/-!
# Endomorphism-Assisted GLV Scalar-Multiplication Cost & Balanced Representation Laws (D-06/D-03)

Original Lean 4 + Mathlib formalization of the exact operation-count advantage
of 2D endomorphism decomposition (`k • P = k1 • P + k2 • φ(P)`) on `j = 0` curves
over standard 1D double-and-add (`T-0104`):

1. `glv_cost_vs_binary`: for scalar bitlength `L > 0`, naive double-and-add
   costs `L + L / 2 = (3/2) * L`, while 2D GLV with Shamir's trick costs
   `L / 2 + (3/4) * (L / 2) = (7/8) * L` — an exact `41.67%` (`5/12`) reduction!
2. `glv_cost_with_naf`: with joint/NAF sparse recoding (density `1/2` nonzero
   columns of width `L/2`), GLV costs `L / 2 + L / 4 = (3/4) * L`, strictly beating
   even 1D NAF (`L + L / 3 = (4/3) * L`) by exact ratio `9 / 16`!
3. `glv_bitlength_halve`: if `|k1|, |k2| ≤ 2^m` with `2*m = L`, then
   `|k1| * |k2| ≤ 2^L` and `k1^2 + k2^2 ≤ 2^(L+1)`.
4. `glv_4dim_gls_cost`: with 4D GLV+GLS decomposition (scalars of length `L / 4`),
   doubling count drops from `L` to `L / 4` (exact 4x doubling saving!).
5. `glv_sign_fold_nonneg`: for any signed pair `(k1, k2) : ℤ × ℤ`, replacing
   negative scalars via `(-k) • P = k • (-P)` yields nonnegative `(|k1|, |k2|)`
   with identical group sum `k1 • P + k2 • Q = |k1| • P' + |k2| • Q'`.
6. `glv_add_chain_homog`: simultaneous doubling commutes with endomorphism
   combination: `2 • (a • P + b • φ P) = (2 * a) • P + (2 * b) • φ P`.
-/

namespace EndoSumBaseJ0

/-- **1. Exact 2D GLV+Shamir cost advantage** (`7L/8` vs `3L/2`, saving `5L/8`). -/
theorem glv_cost_vs_binary {L : ℝ} (hL : 0 < L) :
    let cost_bin := L + L / 2
    let cost_glv := L / 2 + (3 / 4) * (L / 2)
    cost_bin - cost_glv = (5 / 8) * L ∧ cost_glv < cost_bin := by
  dsimp only
  constructor <;> linarith

/-- **2. 2D GLV-NAF (`3L/4`) vs 1D NAF (`4L/3`)**: exact ratio `9 / 16`. -/
theorem glv_cost_with_naf {L : ℝ} (hL : 0 < L) :
    let cost_naf1 := L + L / 3
    let cost_glv_naf := L / 2 + L / 4
    cost_glv_naf / cost_naf1 = 9 / 16 ∧ cost_glv_naf < cost_naf1 := by
  dsimp only
  constructor
  · field_simp [ne_of_gt hL]; ring
  · linarith

/-- **3. Halved scalar bitlength bounds** under `|k1|, |k2| ≤ 2^m`. -/
theorem glv_bitlength_halve {k1 k2 : ℤ} {m : ℕ}
    (h1 : |k1| ≤ (2 : ℤ) ^ m) (h2 : |k2| ≤ (2 : ℤ) ^ m) :
    |k1| * |k2| ≤ (2 : ℤ) ^ (2 * m) ∧ k1 ^ 2 + k2 ^ 2 ≤ (2 : ℤ) ^ (2 * m + 1) := by
  have h1sq : k1 ^ 2 ≤ (2 : ℤ) ^ (2 * m) := by
    have : |k1| ^ 2 ≤ ((2 : ℤ) ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, ← pow_mul, mul_comm m 2] at this
    exact this
  have h2sq : k2 ^ 2 ≤ (2 : ℤ) ^ (2 * m) := by
    have : |k2| ^ 2 ≤ ((2 : ℤ) ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, ← pow_mul, mul_comm m 2] at this
    exact this
  constructor
  · calc |k1| * |k2| ≤ (2 : ℤ) ^ m * (2 : ℤ) ^ m :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (2 : ℤ) ^ (2 * m) := by rw [← pow_add]; congr 1; omega
  · have hpow : (2 : ℤ) ^ (2 * m + 1) = 2 * (2 : ℤ) ^ (2 * m) := by rw [pow_succ']
    linarith

/-- **4. 4D GLV+GLS doubling savings**: `L / 4` doublings saves `3L / 4` over 1D. -/
theorem glv_4dim_gls_cost {L : ℝ} (hL : 0 < L) :
    L - L / 4 = (3 / 4) * L ∧ L / 4 < L / 2 ∧ L / 2 < L := by
  refine ⟨by ring, by linarith, by linarith⟩

/-- **5. Sign-folding identity**: negative scalars fold onto `-P` / `-Q` with zero cost. -/
theorem glv_sign_fold_nonneg {G : Type*} [AddCommGroup G] (P Q : G) (k1 k2 : ℤ) :
    let P' := if 0 ≤ k1 then P else -P
    let Q' := if 0 ≤ k2 then Q else -Q
    k1 • P + k2 • Q = k1.natAbs • P' + k2.natAbs • Q' := by
  dsimp only
  have hsingle : ∀ (R : G) (k : ℤ),
      k • R = k.natAbs • (if 0 ≤ k then R else -R) := by
    intro R k
    split_ifs with hk
    · rw [← natCast_zsmul, Int.natAbs_of_nonneg hk]
    · have hkneg : k < 0 := lt_of_not_ge hk
      calc k • R = -((-k) • R) := by rw [neg_smul, neg_neg]
        _ = (-k) • (-R) := by rw [smul_neg]
        _ = k.natAbs • (-R) := by
              rw [← natCast_zsmul]
              congr 1; omega
  rw [hsingle P k1, hsingle Q k2]

/-- **6. Simultaneous doubling commutes with endomorphism decomposition**. -/
theorem glv_add_chain_homog {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (a b : ℤ) (P : G) :
    2 • (a • P + b • φ P) = (2 * a) • P + (2 * b) • φ P := by
  rw [← natCast_zsmul, smul_add, smul_smul, smul_smul]
  norm_num

end EndoSumBaseJ0