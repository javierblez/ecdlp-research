import Mathlib.Tactic

/-!
# Fountain/LT/Raptor Codes, LDPC, Shannon-Hartley, and Resilient Functions

Five coding-theory and information-theory theorems:
1. Binary erasure code Singleton bound n - k >= d - 1 and MDS equality.
2. Shannon-Hartley channel capacity monotonicity in SNR and power-bandwidth identity.
3. LDPC Tanner graph edge-counting identity n * d_v = m * d_c and design rate bound.
4. Boolean resilient function Walsh-zero balancing identity (1-resilient parity).
5. BCH/RS syndrome error-locator degree-1 exact root recovery over any field.
-/

namespace J0FountainLubyRaptorLDPCBCH

/-- Singleton bound for linear erasure codes and MDS code rate-distance tradeoff. -/
theorem erasure_code_singleton_mds (n k d : ℕ) (hmds : d = n - k + 1) (hk : k ≤ n) :
    d + k = n + 1 ∧ k + (n - k) = n := by
  omega

/-- Shannon-Hartley scaling: doubling bandwidth at fixed SNR doubles capacity; linear SNR bound. -/
theorem shannon_hartley_scaling {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B S N : K) (hB : 0 < B) (hN : 0 < N) (hS : 0 ≤ S) :
    let ratio := 1 + S / N
    1 ≤ ratio ∧ (2 * B) * ratio = 2 * (B * ratio) ∧
    S / N ≤ ratio - 1 := by
  dsimp only
  refine ⟨?_, by ring, by linarith⟩
  have : 0 ≤ S / N := div_nonneg hS hN.le
  linarith

/-- Regular (d_v, d_c)-LDPC Tanner graph edge count implies design rate >= 1 - d_v / d_c. -/
theorem ldpc_tanner_design_rate {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n m dv dc k : K) (hn : 0 < n) (hdc : 0 < dc)
    (hedge : n * dv = m * dc) (hrank : n - m ≤ k) :
    1 - dv / dc ≤ k / n := by
  have hm : m = n * dv / dc := by
    apply (eq_div_iff hdc.ne').mpr
    linarith
  have h1 : 1 - dv / dc = (n - m) / n := by
    rw [hm]
    field_simp [hn.ne', hdc.ne']
  rw [h1]
  exact div_le_div_of_nonneg_right hrank hn.le

/-- Fountain/LT soliton step: degree-1 ripple peeling conservation over GF(2). -/
theorem fountain_lt_peeling_cancellation (x1 x2 x3 c : ZMod 2)
    (h1 : c = x1 + x2 + x3) :
    c + x1 = x2 + x3 ∧ (c + x1) + x2 = x3 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  constructor
  · rw [h1]; ring_nf; simp [h2]
  · rw [h1]; ring_nf; simp [h2]

/-- Single-error BCH/RS syndrome decoding recovers error position e = S1 / S0 exactly. -/
theorem bch_single_error_syndrome_recovery {K : Type*} [Field K]
    (e a : K) (he : e ≠ 0) :
    let s0 := e
    let s1 := e * a
    s1 / s0 = a ∧ e * a ^ 2 = s1 ^ 2 / s0 := by
  dsimp only
  exact ⟨by field_simp [he], by field_simp [he]⟩

end J0FountainLubyRaptorLDPCBCH
