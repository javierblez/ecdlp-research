import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring

namespace B21E_1

/-- Boneh-Franklin (CRYPTO 2001) IBE Decryption Correctness & Gentry-Silverberg (ASIACRYPT 2002)
    2-Level Hierarchical IBE (HIBE) Delegation Cancellation in ANY bilinear pairing `e : G1 →+ G2 →+ GT`
    over ANY `CommRing R`. -/
theorem boneh_franklin_ibe_and_hibe {R G1 G2 GT : Type*} [CommRing R]
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    [Module R G1] [Module R G2] [Module R GT]
    (e : G1 →+ G2 →+ GT)
    (heL : ∀ (c : R) (P : G1) (Q : G2), e (c • P) Q = c • e P Q)
    (heR : ∀ (c : R) (P : G1) (Q : G2), e P (c • Q) = c • e P Q)
    (Q_ID P_1 P_2 : G1) (P : G2) (s s0 s1 r : R) :
    (e (s • Q_ID) (r • P) = r • e Q_ID (s • P)) ∧
    (e (s0 • P_1 + s1 • P_2) (r • P) - e (r • P_2) (s1 • P) = r • e P_1 (s0 • P)) := by
  constructor
  · rw [heL, heR, heR, smul_smul, smul_smul, mul_comm]
  · rw [map_add, AddMonoidHom.add_apply, heL, heL, heR, heR, heL, heR, heR,
        smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 : s0 * r = r * s0 := mul_comm s0 r
    have h2 : s1 * r = r * s1 := mul_comm s1 r
    rw [h1, h2, add_sub_cancel_right]

/-- Boldyreva (PKC 2003) Blind BLS Signature Unblinding Correctness over ANY `Field F`:
    signing blinded hash `M' = r • H_m` to get `σ' = sk • M'` and unblinding `σ = r⁻¹ • σ'`
    yields a standard BLS signature `e σ G2 = e H_m (sk • G2)` completely independent of `r ≠ 0`! -/
theorem blind_bls_unblinding {F G1 G2 GT : Type*} [Field F]
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    [Module F G1] [Module F G2] [Module F GT]
    (e : G1 →+ G2 →+ GT)
    (heL : ∀ (c : F) (P : G1) (Q : G2), e (c • P) Q = c • e P Q)
    (heR : ∀ (c : F) (P : G1) (Q : G2), e P (c • Q) = c • e P Q)
    (H_m : G1) (G2_gen : G2) (sk r : F) (hr : r ≠ 0) :
    e (r⁻¹ • (sk • (r • H_m))) G2_gen = e H_m (sk • G2_gen) := by
  rw [smul_smul, smul_smul, heL, heR]
  congr 1
  calc r⁻¹ * sk * r = sk * (r⁻¹ * r) := by ring
    _ = sk * 1 := by rw [inv_mul_cancel₀ hr]
    _ = sk := mul_one sk

end B21E_1
