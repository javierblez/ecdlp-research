/-
T-7499 (Schnorr-ECDSA.1, reduction R972).

Formalization of Schnorr special-soundness (forking-lemma) discrete-logarithm
extraction in Lean 4 + Mathlib with zero `sorry` or custom `axiom`.

Given a base generator `P != 0` in a vector space / module over a scalar field `K`
(such as the prime-order subgroup `E(F_p)[r]` over `ZMod r`), a public key
`Q = d • P`, and two accepting Schnorr transcripts `(R, e1, s1)` and `(R, e2, s2)`
sharing the commitment `R` with distinct challenges `e1 != e2`:

    s1 • P = R + e1 • Q
    s2 • P = R + e2 • Q

subtracting the two verification equations eliminates `R` without requiring
knowledge of the commitment nonce, yielding `(s1 - s2) • P = (e1 - e2) • Q`
and exact discrete-logarithm extraction:

    d = (s1 - s2) * (e1 - e2)⁻¹.
-/

import Mathlib

namespace ECDLP
namespace R327

section FieldModule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Scalar multiplication by a nonzero base point `P` over a field `K` is injective. -/
lemma smul_left_injective_of_ne_zero {P : V} (hP : P ≠ 0) :
    Function.Injective (fun c : K => c • P) := by
  intro a b hab
  by_contra hne
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hzero : (a - b) • P = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact hab
  have hP0 : P = 0 := by
    have h' := congrArg (fun v : V => (a - b)⁻¹ • v) hzero
    simpa [smul_smul, inv_mul_cancel₀ hsub] using h'
  exact hP hP0

/-- Scalar-level special-soundness identity: two linear responses `s1 = k + e1 * d`
and `s2 = k + e2 * d` with `e1 != e2` uniquely determine `d = (s1 - s2) * (e1 - e2)⁻¹`. -/
lemma schnorr_scalar_extract (k d e1 e2 s1 s2 : K)
    (hs1 : s1 = k + e1 * d) (hs2 : s2 = k + e2 * d) (he : e1 ≠ e2) :
    d = (s1 - s2) * (e1 - e2)⁻¹ := by
  have he' : e1 - e2 ≠ 0 := sub_ne_zero.mpr he
  have hdiff : d * (e1 - e2) = s1 - s2 := by
    linear_combination -hs1 + hs2
  calc d = d * ((e1 - e2) * (e1 - e2)⁻¹) := by rw [mul_inv_cancel₀ he', mul_one]
    _ = (d * (e1 - e2)) * (e1 - e2)⁻¹ := by rw [mul_assoc]
    _ = (s1 - s2) * (e1 - e2)⁻¹ := by rw [hdiff]

/-- Direct witness extraction without assuming a pre-existing discrete logarithm for `Q`
or `R`: any two valid Schnorr transcripts `(R, e1, s1)` and `(R, e2, s2)` with `e1 != e2`
produce a valid discrete-logarithm witness `((s1 - s2) * (e1 - e2)⁻¹) • P = Q`. -/
theorem H1_witness_extraction (P Q R : V) (e1 e2 s1 s2 : K)
    (hv1 : s1 • P = R + e1 • Q)
    (hv2 : s2 • P = R + e2 • Q)
    (he : e1 ≠ e2) :
    ((s1 - s2) * (e1 - e2)⁻¹) • P = Q := by
  have he' : e1 - e2 ≠ 0 := sub_ne_zero.mpr he
  have hsub : (s1 - s2) • P = (e1 - e2) • Q := by
    calc (s1 - s2) • P = s1 • P - s2 • P := sub_smul s1 s2 P
      _ = (R + e1 • Q) - (R + e2 • Q) := by rw [hv1, hv2]
      _ = e1 • Q - e2 • Q := add_sub_add_left_eq_sub (e1 • Q) (e2 • Q) R
      _ = (e1 - e2) • Q := (sub_smul e1 e2 Q).symm
  calc ((s1 - s2) * (e1 - e2)⁻¹) • P
      = ((e1 - e2)⁻¹ * (s1 - s2)) • P := by rw [mul_comm]
    _ = (e1 - e2)⁻¹ • ((s1 - s2) • P) := mul_smul (e1 - e2)⁻¹ (s1 - s2) P
    _ = (e1 - e2)⁻¹ • ((e1 - e2) • Q) := by rw [hsub]
    _ = ((e1 - e2)⁻¹ * (e1 - e2)) • Q := (mul_smul (e1 - e2)⁻¹ (e1 - e2) Q).symm
    _ = (1 : K) • Q := by rw [inv_mul_cancel₀ he']
    _ = Q := one_smul K Q

/-- `ECDLP.R327.H1`: Exact Schnorr special-soundness / forking-lemma key extraction.
Given `P != 0`, `Q = d • P`, and two valid Schnorr transcripts `(R, e1, s1)` and
`(R, e2, s2)` sharing commitment `R` with `e1 != e2`, the secret key `d` is uniquely
recovered as `d = (s1 - s2) * (e1 - e2)⁻¹`. -/
theorem H1 (P Q R : V) (d e1 e2 s1 s2 : K)
    (hP : P ≠ 0)
    (hQ : Q = d • P)
    (hv1 : s1 • P = R + e1 • Q)
    (hv2 : s2 • P = R + e2 • Q)
    (he : e1 ≠ e2) :
    d = (s1 - s2) * (e1 - e2)⁻¹ := by
  apply smul_left_injective_of_ne_zero hP
  change d • P = ((s1 - s2) * (e1 - e2)⁻¹) • P
  rw [← hQ]
  exact (H1_witness_extraction P Q R e1 e2 s1 s2 hv1 hv2 he).symm

end FieldModule

/-- Specialization of Schnorr special-soundness extraction to `ZMod r` for prime subgroup
order `r`, matching modular arithmetic `d ≡ (s1 - s2) * (e1 - e2)⁻¹ (mod r)`. -/
theorem H1_zmod (r : ℕ) [Fact (Nat.Prime r)] (k d e1 e2 s1 s2 : ZMod r)
    (hs1 : s1 = k + e1 * d) (hs2 : s2 = k + e2 * d) (he : e1 ≠ e2) :
    d = (s1 - s2) * (e1 - e2)⁻¹ :=
  schnorr_scalar_extract k d e1 e2 s1 s2 hs1 hs2 he

end R327
end ECDLP
