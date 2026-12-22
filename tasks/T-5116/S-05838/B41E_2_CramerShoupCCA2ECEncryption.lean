import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B41E_2

def csValid {G : Type*} [AddCommGroup G]
    (x1 x2 y1 y2 α : ℤ) (U1 U2 V : G) : Prop :=
  V = (x1 + α * y1) • U1 + (x2 + α * y2) • U2

/-- Cramer-Shoup (CRYPTO 1998) CCA2-Secure Elliptic-Curve Encryption: Validity-Tag & Decryption
    Completeness, DDH Soundness & Exact Non-DDH `(r1 - r2)` Key-Independence Obstruction Theorem. -/
theorem cramer_shoup_cca2_ec_encryption {G : Type*} [AddCommGroup G]
    (G1 G2 : G) (x1 x2 y1 y2 z : ℤ) :
    let C := x1 • G1 + x2 • G2
    let D := y1 • G1 + y2 • G2
    let H := z • G1
    (∀ (M : G) (r α : ℤ),
      let U1 := r • G1
      let U2 := r • G2
      let E := M + r • H
      let V := r • C + (r * α) • D
      csValid x1 x2 y1 y2 α U1 U2 V ∧ E - z • U1 = M) ∧
    (∀ (w r1 r2 α : ℤ), G2 = w • G1 →
      let U1 := r1 • G1
      let U2 := r2 • G2
      let Vddh := r1 • C + (r1 * α) • D
      let Vchk := (x1 + α * y1) • U1 + (x2 + α * y2) • U2
      Vddh - Vchk = ((r1 - r2) * (x2 + α * y2) * w) • G1) := by
  dsimp only
  set C := x1 • G1 + x2 • G2
  set D := y1 • G1 + y2 • G2
  set H := z • G1
  constructor
  · intro M r α
    refine ⟨?_, ?_⟩
    · unfold csValid
      dsimp only [C, D]
      rw [zsmul_add, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
      rw [← mul_zsmul, ← mul_zsmul]
      have h1 : (x1 + α * y1) * r = r * x1 + r * α * y1 := by ring
      have h2 : (x2 + α * y2) * r = r * x2 + r * α * y2 := by ring
      rw [h1, h2, add_zsmul, add_zsmul]; abel
    · dsimp only [H]
      rw [← mul_zsmul, ← mul_zsmul, mul_comm z r]; abel
  · intro w r1 r2 α hG2
    dsimp only [C, D]
    rw [hG2, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [zsmul_add, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [← mul_zsmul, ← mul_zsmul]
    calc (r1 * x1) • G1 + (r1 * (x2 * w)) • G1 + ((r1 * α * y1) • G1 + (r1 * α * (y2 * w)) • G1) -
          (((x1 + α * y1) * r1) • G1 + ((x2 + α * y2) * r2 * w) • G1)
        = ((r1 * x1 + r1 * (x2 * w) + (r1 * α * y1 + r1 * α * (y2 * w))) -
           ((x1 + α * y1) * r1 + (x2 + α * y2) * r2 * w)) • G1 := by
          simp only [sub_zsmul, add_zsmul]; abel
      _ = ((r1 - r2) * (x2 + α * y2) * w) • G1 := by rw [show
        (r1 * x1 + r1 * (x2 * w) + (r1 * α * y1 + r1 * α * (y2 * w))) -
        ((x1 + α * y1) * r1 + (x2 + α * y2) * r2 * w) =
        (r1 - r2) * (x2 + α * y2) * w by ring]

end B41E_2
