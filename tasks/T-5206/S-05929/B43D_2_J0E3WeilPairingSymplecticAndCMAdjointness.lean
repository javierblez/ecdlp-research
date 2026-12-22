import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B43D_2

abbrev E3 := ZMod 3 × ZMod 3

def phi3 (P : E3) : E3 := (-P.2, P.1 - P.2)
def phi3Bar (P : E3) : E3 := (P.2 - P.1, -P.1)

def symp3 (P Q : E3) : ZMod 3 := P.1 * Q.2 - P.2 * Q.1

def e3 {F : Type*} [Field F] (ω : F) (P Q : E3) : F :=
  ω ^ (symp3 P Q).val

private theorem ω_pow_add_zmod3 {F : Type*} [Field F] (ω : F) (hω3 : ω ^ 3 = 1) (x y : ZMod 3) :
    ω ^ (x + y).val = ω ^ x.val * ω ^ y.val := by
  rw [ZMod.val_add]
  have hq : 3 * ((x.val + y.val) / 3) + (x.val + y.val) % 3 = x.val + y.val := Nat.div_add_mod _ 3
  calc ω ^ ((x.val + y.val) % 3)
      = ω ^ ((x.val + y.val) % 3) * (ω ^ 3) ^ ((x.val + y.val) / 3) := by rw [hω3, one_pow, mul_one]
    _ = ω ^ (3 * ((x.val + y.val) / 3) + (x.val + y.val) % 3) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ω ^ (x.val + y.val) := by rw [hq]
    _ = ω ^ x.val * ω ^ y.val := pow_add ω x.val y.val

private theorem ω_pow_neg_zmod3 {F : Type*} [Field F] (ω : F) (hω3 : ω ^ 3 = 1) (x : ZMod 3) :
    ω ^ (-x).val = (ω ^ x.val)⁻¹ := by
  have h : ω ^ (-x).val * ω ^ x.val = 1 := by
    rw [← ω_pow_add_zmod3 ω hω3, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

/-- `j = 0` `E[3]` Symplectic Weil Pairing `e_3`, Alternating Non-Degeneracy, CM Adjointness &
    Symplectic CM Invariance (`e_3(φ P, φ Q) = e_3(P, Q)`) Theorem over ANY `Field F`. -/
theorem j0_e3_weil_pairing_symplectic_and_cm_adjointness {F : Type*} [Field F]
    (ω : F) (hω : ω ^ 2 + ω + 1 = 0) (hω1 : ω ≠ 1) :
    (∀ P Q R : E3, e3 ω (P + Q) R = e3 ω P R * e3 ω Q R ∧
                   e3 ω P (Q + R) = e3 ω P Q * e3 ω P R) ∧
    (∀ P Q : E3, e3 ω P P = 1 ∧ e3 ω Q P = (e3 ω P Q)⁻¹) ∧
    (∀ P : E3, (∀ Q : E3, e3 ω P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E3, phi3 (phi3 P) + phi3 P + P = (0, 0) ∧
                 e3 ω (phi3 P) Q = e3 ω P (phi3Bar Q) ∧
                 e3 ω (phi3 P) (phi3 Q) = e3 ω P Q) := by
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
      _ = 1 := by rw [hω]; ring
  have hω2ne1 : ω ^ 2 ≠ 1 := by
    intro h2
    have : ω = 1 := by
      calc ω = ω ^ 3 / ω ^ 2 := by
            have hω0 : ω ≠ 0 := fun h0 => by rw [h0] at hω3; norm_num at hω3
            field_simp [hω0]
        _ = 1 / 1 := by rw [hω3, h2]
        _ = 1 := by norm_num
    exact hω1 this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P Q R
    constructor
    · unfold e3
      have hs : symp3 (P + Q) R = symp3 P R + symp3 Q R := by
        unfold symp3; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ω_pow_add_zmod3 ω hω3]
    · unfold e3
      have hs : symp3 P (Q + R) = symp3 P Q + symp3 P R := by
        unfold symp3; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ω_pow_add_zmod3 ω hω3]
  · intro P Q
    constructor
    · unfold e3 symp3
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e3
      have hs : symp3 Q P = -symp3 P Q := by unfold symp3; ring
      rw [hs, ω_pow_neg_zmod3 ω hω3]
  · intro P hall
    have h1 := hall (0, 1)
    have h2 := hall (1, 0)
    unfold e3 symp3 at h1 h2
    have h1' : ω ^ P.1.val = 1 := by simpa using h1
    have h2' : ω ^ (-P.2).val = 1 := by simpa using h2
    have hpow_zero : ∀ z : ZMod 3, ω ^ z.val = 1 → z = 0 := by
      intro z hz
      have hlt : z.val < 3 := z.val_lt
      have hcases : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 := by omega
      rcases hcases with h0 | h1v | h2v
      · exact (ZMod.val_eq_zero z).mp h0
      · rw [h1v, pow_one] at hz; exact absurd hz hω1
      · rw [h2v] at hz; exact absurd hz hω2ne1
    exact Prod.ext (hpow_zero P.1 h1') (neg_eq_zero.mp (hpow_zero (-P.2) h2'))
  · intro P Q
    refine ⟨?_, ?_, ?_⟩
    · apply Prod.ext <;> simp [phi3] <;> ring
    · unfold e3 symp3 phi3 phi3Bar
      congr 2; ring
    · unfold e3 symp3 phi3
      congr 2; ring

end B43D_2
