import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R115.3: Full Bulletproofs IPA Commitment Decomposition
In any AddCommGroup, given `P = a1 • G1 + a2 • G2 + (a1 * b1 + a2 * b2) • H`,
`L = a1 • G2 + (a1 * b2) • H`, and `R = a2 • G1 + (a2 * b1) • H`,
the folded commitment `(u * u) • L + P + (v * v) • R` decomposes cleanly into
generator-folding and inner-product-folding terms.
-/

theorem ipa_full_commitment_decomp
    {G : Type*} [AddCommGroup G]
    (G1 G2 H P L R : G)
    (a1 a2 b1 b2 u v : ℤ)
    (hP : P = a1 • G1 + a2 • G2 + (a1 * b1 + a2 * b2) • H)
    (hL : L = a1 • G2 + (a1 * b2) • H)
    (hR : R = a2 • G1 + (a2 * b1) • H) :
    (u * u) • L + P + (v * v) • R =
      ((u * u) • (a1 • G2) + (a1 • G1 + a2 • G2) + (v * v) • (a2 • G1)) +
      ((u * u) • ((a1 * b2) • H) + ((a1 * b1 + a2 * b2) • H) + (v * v) • ((a2 * b1) • H)) := by
  rw [hP, hL, hR, smul_add, smul_add]
  abel
