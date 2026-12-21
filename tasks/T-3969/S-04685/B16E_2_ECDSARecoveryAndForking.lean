import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Abel

namespace B16E_2

/-- ECDSA public-key recovery (`ecrecover`, used in Ethereum) and signature malleability
    over ANY scalar field `F` and `F`-module `G`:
    1. From `s • R = z • P + r • Q` with `r ≠ 0`, `Q` is uniquely recovered as `r⁻¹ • (s • R - z • P)`.
    2. Negating both `s` and `R` gives `(-s) • (-R) = z • P + r • Q` (explaining BIP-62 / EIP-2 low-S
       malleability since `-R` has the same `x`-coordinate `r`!). -/
theorem ecdsa_key_recovery_and_malleability {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P Q R : G) (r s z : F) (hr : r ≠ 0)
    (hver : s • R = z • P + r • Q) :
    (Q = r⁻¹ • (s • R - z • P)) ∧
    ((-s) • (-R) = z • P + r • Q) := by
  constructor
  · have hsub : s • R - z • P = r • Q := by rw [hver]; abel
    rw [hsub, smul_smul, inv_mul_cancel₀ hr, one_smul]
  · rw [neg_smul, smul_neg, neg_neg, hver]

/-- Pointcheval-Stern Forking Lemma discrete-logarithm extraction over ANY scalar field `F`
    and `F`-module `G`: given two accepting Schnorr / Sigma-protocol transcripts `(R, c1, s1)`
    and `(R, c2, s2)` with identical commitment `R` and distinct challenges `c1 ≠ c2`,
    `x = (c1 - c2)⁻¹ * (s1 - s2)` is an EXACT discrete logarithm of `Y` with respect to `P`
    (`x • P = Y`), directly reducing Schnorr EUF-CMA unforgeability to ECDLP. -/
theorem pointcheval_stern_forking_extraction {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P Y R : G) (c1 c2 s1 s2 : F) (hne : c1 ≠ c2)
    (h1 : s1 • P = R + c1 • Y) (h2 : s2 • P = R + c2 • Y) :
    ((c1 - c2)⁻¹ * (s1 - s2)) • P = Y := by
  have hdiff : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (s1 - s2) • P = (c1 - c2) • Y := by
    rw [sub_smul, sub_smul, h1, h2]
    abel
  calc ((c1 - c2)⁻¹ * (s1 - s2)) • P
      = (c1 - c2)⁻¹ • ((s1 - s2) • P) := by rw [mul_smul]
    _ = (c1 - c2)⁻¹ • ((c1 - c2) • Y) := by rw [hsub]
    _ = ((c1 - c2)⁻¹ * (c1 - c2)) • Y := by rw [smul_smul]
    _ = (1 : F) • Y := by rw [inv_mul_cancel₀ hdiff]
    _ = Y := one_smul F Y

end B16E_2
