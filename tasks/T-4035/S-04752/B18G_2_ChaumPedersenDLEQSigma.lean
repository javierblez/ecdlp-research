import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Abel

namespace B18G_2

/-- Chaum-Pedersen DLEQ verifier predicate for statement `(P, Q, Y, Z)` and transcript `(A, B, c, s)`. -/
def dleqVerify {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P Q Y Z A B : G) (c s : F) : Prop :=
  s • P = A + c • Y ∧ s • Q = B + c • Z

/-- Complete 3-axiom Sigma-protocol formalization of Chaum-Pedersen DLEQ over ANY field `F` and
    `F`-module `G`:
    1. **Completeness**: honest transcript `(k•P, k•Q, c, k + c*x)` passes `dleqVerify`.
    2. **Special Soundness**: any two accepting transcripts `(A, B, c1, s1)` and `(A, B, c2, s2)`
       with `c1 ≠ c2` extract witness `x = (c1 - c2)⁻¹ * (s1 - s2)` satisfying `x•P = Y ∧ x•Q = Z`.
    3. **HVZK Simulation**: for any `(c, s)`, the witness-free simulator `(s•P - c•Y, s•Q - c•Z)`
       passes `dleqVerify` identically. -/
theorem chaum_pedersen_dleq_sigma_protocol {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P Q Y Z A B : G) :
    (∀ x k c : F, Y = x • P → Z = x • Q →
      dleqVerify P Q Y Z (k • P) (k • Q) c (k + c * x)) ∧
    (∀ c1 c2 s1 s2 : F, c1 ≠ c2 →
      dleqVerify P Q Y Z A B c1 s1 → dleqVerify P Q Y Z A B c2 s2 →
      ((c1 - c2)⁻¹ * (s1 - s2)) • P = Y ∧ ((c1 - c2)⁻¹ * (s1 - s2)) • Q = Z) ∧
    (∀ c s : F, dleqVerify P Q Y Z (s • P - c • Y) (s • Q - c • Z) c s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x k c hY hZ
    unfold dleqVerify
    rw [hY, hZ, add_smul, add_smul, mul_smul, mul_smul]
    exact ⟨rfl, rfl⟩
  · intro c1 c2 s1 s2 hne ⟨hP1, hQ1⟩ ⟨hP2, hQ2⟩
    have hdiff : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
    have hPsub : (s1 - s2) • P = (c1 - c2) • Y := by
      rw [sub_smul, sub_smul, hP1, hP2]; abel
    have hQsub : (s1 - s2) • Q = (c1 - c2) • Z := by
      rw [sub_smul, sub_smul, hQ1, hQ2]; abel
    constructor
    · calc ((c1 - c2)⁻¹ * (s1 - s2)) • P
          = (c1 - c2)⁻¹ • ((s1 - s2) • P) := by rw [mul_smul]
        _ = (c1 - c2)⁻¹ • ((c1 - c2) • Y) := by rw [hPsub]
        _ = ((c1 - c2)⁻¹ * (c1 - c2)) • Y := by rw [smul_smul]
        _ = (1 : F) • Y := by rw [inv_mul_cancel₀ hdiff]
        _ = Y := one_smul F Y
    · calc ((c1 - c2)⁻¹ * (s1 - s2)) • Q
          = (c1 - c2)⁻¹ • ((s1 - s2) • Q) := by rw [mul_smul]
        _ = (c1 - c2)⁻¹ • ((c1 - c2) • Z) := by rw [hQsub]
        _ = ((c1 - c2)⁻¹ * (c1 - c2)) • Z := by rw [smul_smul]
        _ = (1 : F) • Z := by rw [inv_mul_cancel₀ hdiff]
        _ = Z := one_smul F Z
  · intro c s
    unfold dleqVerify
    exact ⟨by abel, by abel⟩

end B18G_2
