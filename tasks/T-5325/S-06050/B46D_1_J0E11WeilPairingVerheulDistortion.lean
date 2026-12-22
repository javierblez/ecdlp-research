import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B46D_1

abbrev E11 := ZMod 11 × ZMod 11

def phi11 (P : E11) : E11 := (-P.2, P.1 - P.2)
def phi11Bar (P : E11) : E11 := (P.2 - P.1, -P.1)
def symp11 (P Q : E11) : ZMod 11 := P.1 * Q.2 - P.2 * Q.1

def e11 {F : Type*} [Field F] (ζ : F) (P Q : E11) : F :=
  ζ ^ (symp11 P Q).val

private theorem ζ_pow_add_zmod11 {F : Type*} [Field F] (ζ : F) (hζ11 : ζ ^ 11 = 1) (x y : ZMod 11) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 11 * ((x.val + y.val) / 11) + (x.val + y.val) % 11 = x.val + y.val := Nat.div_add_mod _ 11
  calc ζ ^ ((x.val + y.val) % 11)
      = ζ ^ ((x.val + y.val) % 11) * (ζ ^ 11) ^ ((x.val + y.val) / 11) := by rw [hζ11, one_pow, mul_one]
    _ = ζ ^ (11 * ((x.val + y.val) / 11) + (x.val + y.val) % 11) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod11 {F : Type*} [Field F] (ζ : F) (hζ11 : ζ ^ 11 = 1) (x : ZMod 11) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod11 ζ hζ11, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod11_norm_ne_zero : ∀ a b : ZMod 11, a ^ 2 - a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide

/-- `j = 0` Inert-Prime `E[11]` Symplectic Weil Pairing `e_{11}`, CM Adjointness & Universal Verheul
    Distortion-Map Self-Pairing Non-Degeneracy (`∀ P ≠ 0, e_{11}(P, φ P) ≠ 1`) over ANY `Field F`. -/
theorem j0_e11_weil_pairing_verheul_distortion {F : Type*} [Field F]
    (ζ : F) (hζ11 : ζ ^ 11 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 11 → ζ ^ k ≠ 1) :
    (∀ P Q R : E11, e11 ζ (P + Q) R = e11 ζ P R * e11 ζ Q R ∧
                    e11 ζ P (Q + R) = e11 ζ P Q * e11 ζ P R) ∧
    (∀ P Q : E11, e11 ζ P P = 1 ∧ e11 ζ Q P = (e11 ζ P Q)⁻¹) ∧
    (∀ P : E11, (∀ Q : E11, e11 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E11, e11 ζ (phi11 P) Q = e11 ζ P (phi11Bar Q) ∧ e11 ζ (phi11 P) (phi11 Q) = e11 ζ P Q) ∧
    (∀ P : E11, symp11 P (phi11 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2) ∧
    (∀ P : E11, P ≠ (0, 0) → e11 ζ P (phi11 P) ≠ 1) := by
  have hpow0 : ∀ z : ZMod 11, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  have hself : ∀ P : E11, symp11 P (phi11 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2 := fun P => by
    unfold symp11 phi11; ring
  refine ⟨?_, ?_, ?_, ?_, hself, ?_⟩
  · intro P Q R
    constructor
    · unfold e11
      have hs : symp11 (P + Q) R = symp11 P R + symp11 Q R := by
        unfold symp11; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod11 ζ hζ11]
    · unfold e11
      have hs : symp11 P (Q + R) = symp11 P Q + symp11 P R := by
        unfold symp11; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod11 ζ hζ11]
  · intro P Q
    constructor
    · unfold e11 symp11
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e11
      have hs : symp11 Q P = -symp11 P Q := by unfold symp11; ring
      rw [hs, ζ_pow_neg_zmod11 ζ hζ11]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e11, symp11] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e11, symp11] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e11 symp11 phi11 phi11Bar; congr 2; ring
    · unfold e11 symp11 phi11; congr 2; ring
  · intro P hP0 he1
    have h0 : symp11 P (phi11 P) = 0 := hpow0 _ he1
    rw [hself P] at h0
    rcases zmod11_norm_ne_zero P.1 P.2 h0 with ⟨h1, h2⟩
    exact hP0 (Prod.ext h1 h2)

end B46D_1
