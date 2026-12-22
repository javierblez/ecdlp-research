import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B40E_2

def vesVerify {G1 G2 GT : Type*} [CommGroup GT]
    (e : G1 → G2 → GT) (G10 : G1) (G20 v vA : G2) (H ω μ1 : G1) (μ2 : G2) : Prop :=
  e ω G20 = e H v * e μ1 vA ∧ e μ1 G20 = e G10 μ2

/-- Boneh-Gentry-Lynn-Shacham (EUROCRYPT 2003, `BGLS03`) Verifiable Encrypted Signatures (Fair
    Exchange): Public Verification Completeness, Adjudicator Resolution & Soundness Theorem. -/
theorem bgls03_verifiable_encrypted_signatures
    {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT)
    (he_add1 : ∀ A B C, e (A + B) C = e A C * e B C)
    (he_z1 : ∀ (k : ℤ) A B, e (k • A) B = (e A B) ^ k)
    (he_z2 : ∀ (k : ℤ) A B, e A (k • B) = (e A B) ^ k)
    (G10 : G1) (G20 : G2) (x xA : ℤ) :
    let v := x • G20
    let PA := xA • G10
    let vA := xA • G20
    (∀ (H : G1) (r : ℤ),
      let ω := x • H + r • PA
      let μ1 := r • G10
      let μ2 := r • G20
      vesVerify e G10 G20 v vA H ω μ1 μ2 ∧ ω - xA • μ1 = x • H) ∧
    (∀ (H ω μ1 : G1) (μ2 : G2),
      vesVerify e G10 G20 v vA H ω μ1 μ2 →
      e (ω - xA • μ1) G20 = e H v) := by
  dsimp only
  set v := x • G20
  set PA := xA • G10
  set vA := xA • G20
  have he_sub1 : ∀ A B C, e (A - B) C = e A C * (e B C)⁻¹ := fun A B C => by
    have h0 : e (A - B) C * e B C = e A C := by
      rw [← he_add1, sub_add_cancel]
    exact eq_mul_inv_of_mul_eq h0
  constructor
  · intro H r
    refine ⟨?_, ?_⟩
    · unfold vesVerify
      constructor
      · dsimp only [v, PA, vA]
        rw [he_add1, he_z1, he_z1, he_z1, he_z2, he_z1, he_z2, ← zpow_mul, mul_comm xA r]
      · rw [he_z1, he_z2]
    · dsimp only [PA]
      rw [← mul_zsmul, ← mul_zsmul, mul_comm r xA]; abel
  · intro H ω μ1 μ2 ⟨hv1, _⟩
    have hμ : e μ1 vA = (e μ1 G20) ^ xA := by dsimp only [vA]; exact he_z2 xA μ1 G20
    rw [he_sub1, hv1, he_z1, hμ]
    exact mul_inv_cancel_right (e H v) ((e μ1 G20) ^ xA)

end B40E_2
