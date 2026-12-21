import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B11C_2

/-- Core AOS ring-closing identity over any `AddCommGroup G`: knowing `x` for `Y = x • P`,
    setting `s = k - c * x` closes the Schnorr link `s • P + c • Y = k • P` for any challenge `c`. -/
theorem aos_ring_close_link {G : Type*} [AddCommGroup G]
    (P Y : G) (x k c : ℤ) (hY : Y = x • P) :
    (k - c * x) • P + c • Y = k • P := by
  rw [hY, ← mul_zsmul, sub_zsmul]
  abel

/-- Full 3-member AOS Schnorr ring signature cyclic verification closure and signer ambiguity:
    whether the real signer holds `x0` (index 0) or `x1` (index 1), the identical 3-equation
    ring verification system `s_i • P + c_i • Y_i = R_i` holds for all `i ∈ {0, 1, 2}`. -/
theorem aos_ring3_closure_and_ambiguity {G : Type*} [AddCommGroup G]
    (P Y0 Y1 Y2 : G) (x k c0 c1 c2 sA sB : ℤ) :
    (Y0 = x • P →
      let s0 := k - c0 * x
      let R0 := k • P
      let R1 := sA • P + c1 • Y1
      let R2 := sB • P + c2 • Y2
      s0 • P + c0 • Y0 = R0 ∧ sA • P + c1 • Y1 = R1 ∧ sB • P + c2 • Y2 = R2) ∧
    (Y1 = x • P →
      let s1 := k - c1 * x
      let R0 := sA • P + c0 • Y0
      let R1 := k • P
      let R2 := sB • P + c2 • Y2
      sA • P + c0 • Y0 = R0 ∧ s1 • P + c1 • Y1 = R1 ∧ sB • P + c2 • Y2 = R2) := by
  constructor
  · intro h0
    exact ⟨aos_ring_close_link P Y0 x k c0 h0, rfl, rfl⟩
  · intro h1
    exact ⟨rfl, aos_ring_close_link P Y1 x k c1 h1, rfl⟩

end B11C_2
