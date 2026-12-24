import Mathlib.Tactic

/-!
# T-8368 companion: 4D GLS radix-M scalar range coverage

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R403J0`
proving `ECDLP.R403J0.H2`: for `M > 0` and `0 ≤ k_i < M` (`i=0..3`),
`0 ≤ k0 + k1*M + k2*M^2 + k3*M^3 < M^4`.
-/

namespace ECDLP.R403J0

/-- **T-8368 target theorem `ECDLP.R403J0.H2`**: 4-digit radix-`M` range
coverage over integers for positive base `M` and digits `0 ≤ k_i < M`. -/
theorem H2 (M k0 k1 k2 k3 : ℤ) (hM : 0 < M)
    (h0 : 0 ≤ k0 ∧ k0 < M)
    (h1 : 0 ≤ k1 ∧ k1 < M)
    (h2 : 0 ≤ k2 ∧ k2 < M)
    (h3 : 0 ≤ k3 ∧ k3 < M) :
    0 ≤ k0 + k1 * M + k2 * M ^ 2 + k3 * M ^ 3 ∧
    k0 + k1 * M + k2 * M ^ 2 + k3 * M ^ 3 < M ^ 4 := by
  have hM0 : 0 ≤ M := le_of_lt hM
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM0 3
  have hlow : 0 ≤ k0 + k1 * M + k2 * M ^ 2 + k3 * M ^ 3 := by
    have hk0 : 0 ≤ k0 := h0.1
    have hk1 : 0 ≤ k1 * M := mul_nonneg h1.1 hM0
    have hk2 : 0 ≤ k2 * M ^ 2 := mul_nonneg h2.1 hM2
    have hk3 : 0 ≤ k3 * M ^ 3 := mul_nonneg h3.1 hM3
    linarith
  have hb0 : k0 ≤ M - 1 := by linarith [h0.2]
  have hb1 : k1 ≤ M - 1 := by linarith [h1.2]
  have hb2 : k2 ≤ M - 1 := by linarith [h2.2]
  have hb3 : k3 ≤ M - 1 := by linarith [h3.2]
  have hterm1 : k1 * M ≤ (M - 1) * M :=
    mul_le_mul_of_nonneg_right hb1 hM0
  have hterm2 : k2 * M ^ 2 ≤ (M - 1) * M ^ 2 :=
    mul_le_mul_of_nonneg_right hb2 hM2
  have hterm3 : k3 * M ^ 3 ≤ (M - 1) * M ^ 3 :=
    mul_le_mul_of_nonneg_right hb3 hM3
  have hupper_le :
      k0 + k1 * M + k2 * M ^ 2 + k3 * M ^ 3 ≤
        (M - 1) + (M - 1) * M + (M - 1) * M ^ 2 + (M - 1) * M ^ 3 := by
    linarith
  have hgeom : (M - 1) + (M - 1) * M + (M - 1) * M ^ 2 +
      (M - 1) * M ^ 3 = M ^ 4 - 1 := by
    ring
  have hlt : M ^ 4 - 1 < M ^ 4 := by linarith
  exact ⟨hlow, by linarith⟩

/-- Natural-number variant for positive base `M : ℕ` with digits `k_i < M`. -/
theorem H2_nat (M : ℕ) (hM : 0 < M)
    (k0 k1 k2 k3 : ℕ)
    (h0 : k0 < M) (h1 : k1 < M) (h2 : k2 < M) (h3 : k3 < M) :
    k0 + k1 * M + k2 * M ^ 2 + k3 * M ^ 3 < M ^ 4 := by
  have hcast := (H2 (M : ℤ) (k0 : ℤ) (k1 : ℤ) (k2 : ℤ) (k3 : ℤ)
    (by exact_mod_cast hM)
    ⟨by positivity, by exact_mod_cast h0⟩
    ⟨by positivity, by exact_mod_cast h1⟩
    ⟨by positivity, by exact_mod_cast h2⟩
    ⟨by positivity, by exact_mod_cast h3⟩).2
  have hsum : ((k0 + k1 * M + k2 * M ^ 2 + k3 * M ^ 3 : ℕ) : ℤ) <
      ((M ^ 4 : ℕ) : ℤ) := by
    simpa using hcast
  exact_mod_cast hsum

end ECDLP.R403J0
