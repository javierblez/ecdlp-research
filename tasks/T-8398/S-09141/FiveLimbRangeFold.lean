import Mathlib.Tactic

/-!
# T-8398 companion: libsecp256k1 5-limb 52-bit range bound and folding identity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R404J0`
proving `ECDLP.R404J0.H2`: for `L > 0, T > 0`, `0 ≤ a_i < L` (`i<4`),
`0 ≤ a_4 < T`, and `L^5 = 16*B`,
`0 ≤ sum_{i=0}^4 a_i L^i < L^4*T` and `(B - c) ∣ (L^5 - 16*c)`.
-/

namespace ECDLP.R404J0

/-- **T-8398 target theorem `ECDLP.R404J0.H2`**: 5-limb base-`L` range bound
and the folding congruence identity `L^5 = 16*B`. -/
theorem H2 (L T B c a0 a1 a2 a3 a4 : ℤ)
    (hL : 0 < L)
    (hT : 0 < T)
    (ha0 : 0 ≤ a0 ∧ a0 < L)
    (ha1 : 0 ≤ a1 ∧ a1 < L)
    (ha2 : 0 ≤ a2 ∧ a2 < L)
    (ha3 : 0 ≤ a3 ∧ a3 < L)
    (ha4 : 0 ≤ a4 ∧ a4 < T)
    (hB : L ^ 5 = 16 * B) :
    0 ≤ a0 + a1 * L + a2 * L ^ 2 + a3 * L ^ 3 + a4 * L ^ 4 ∧
    a0 + a1 * L + a2 * L ^ 2 + a3 * L ^ 3 + a4 * L ^ 4 < L ^ 4 * T ∧
    (B - c) ∣ (L ^ 5 - 16 * c) := by
  have hL0 : 0 ≤ L := le_of_lt hL
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have hL3 : 0 ≤ L ^ 3 := pow_nonneg hL0 3
  have hL4 : 0 ≤ L ^ 4 := pow_nonneg hL0 4
  have hlow : 0 ≤ a0 + a1 * L + a2 * L ^ 2 + a3 * L ^ 3 + a4 * L ^ 4 := by
    have h0 : 0 ≤ a0 := ha0.1
    have h1 : 0 ≤ a1 * L := mul_nonneg ha1.1 hL0
    have h2 : 0 ≤ a2 * L ^ 2 := mul_nonneg ha2.1 hL2
    have h3 : 0 ≤ a3 * L ^ 3 := mul_nonneg ha3.1 hL3
    have h4 : 0 ≤ a4 * L ^ 4 := mul_nonneg ha4.1 hL4
    linarith
  have hb0 : a0 ≤ L - 1 := by linarith [ha0.2]
  have hb1 : a1 ≤ L - 1 := by linarith [ha1.2]
  have hb2 : a2 ≤ L - 1 := by linarith [ha2.2]
  have hb3 : a3 ≤ L - 1 := by linarith [ha3.2]
  have hb4 : a4 ≤ T - 1 := by linarith [ha4.2]
  have ht1 : a1 * L ≤ (L - 1) * L :=
    mul_le_mul_of_nonneg_right hb1 hL0
  have ht2 : a2 * L ^ 2 ≤ (L - 1) * L ^ 2 :=
    mul_le_mul_of_nonneg_right hb2 hL2
  have ht3 : a3 * L ^ 3 ≤ (L - 1) * L ^ 3 :=
    mul_le_mul_of_nonneg_right hb3 hL3
  have ht4 : a4 * L ^ 4 ≤ (T - 1) * L ^ 4 :=
    mul_le_mul_of_nonneg_right hb4 hL4
  have hlowle :
      a0 + a1 * L + a2 * L ^ 2 + a3 * L ^ 3 ≤
        (L - 1) + (L - 1) * L + (L - 1) * L ^ 2 + (L - 1) * L ^ 3 := by
    linarith
  have hgeom : (L - 1) + (L - 1) * L + (L - 1) * L ^ 2 +
      (L - 1) * L ^ 3 = L ^ 4 - 1 := by ring
  have hTpos : 1 ≤ T := by linarith
  have hupper :
      a0 + a1 * L + a2 * L ^ 2 + a3 * L ^ 3 + a4 * L ^ 4 < L ^ 4 * T := by
    have hlowlt : a0 + a1 * L + a2 * L ^ 2 + a3 * L ^ 3 < L ^ 4 := by
      rw [hgeom] at hlowle
      linarith
    have hadd : a4 * L ^ 4 ≤ (T - 1) * L ^ 4 := ht4
    nlinarith [hlowlt, hadd, hL4, hTpos]
  have hfold : (B - c) ∣ (L ^ 5 - 16 * c) := by
    refine ⟨16, ?_⟩
    rw [hB]
    ring
  exact ⟨hlow, hupper, hfold⟩

end ECDLP.R404J0
