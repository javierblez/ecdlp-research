import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B47D_1

abbrev E17 := ZMod 17 × ZMod 17

def phi17 (P : E17) : E17 := (-P.2, P.1 - P.2)
def phi17Bar (P : E17) : E17 := (P.2 - P.1, -P.1)
def symp17 (P Q : E17) : ZMod 17 := P.1 * Q.2 - P.2 * Q.1

def e17 {F : Type*} [Field F] (ζ : F) (P Q : E17) : F :=
  ζ ^ (symp17 P Q).val

private theorem ζ_pow_add_zmod17 {F : Type*} [Field F] (ζ : F) (hζ17 : ζ ^ 17 = 1) (x y : ZMod 17) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 17 * ((x.val + y.val) / 17) + (x.val + y.val) % 17 = x.val + y.val := Nat.div_add_mod _ 17
  calc ζ ^ ((x.val + y.val) % 17)
      = ζ ^ ((x.val + y.val) % 17) * (ζ ^ 17) ^ ((x.val + y.val) / 17) := by rw [hζ17, one_pow, mul_one]
    _ = ζ ^ (17 * ((x.val + y.val) / 17) + (x.val + y.val) % 17) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod17 {F : Type*} [Field F] (ζ : F) (hζ17 : ζ ^ 17 = 1) (x : ZMod 17) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod17 ζ hζ17, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod17_norm_ne_zero : ∀ a b : ZMod 17, a ^ 2 - a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide

/-- `j = 0` Inert-Prime `E[17]` Symplectic Weil Pairing `e_{17}`, CM Adjointness & Universal Verheul
    Distortion-Map Self-Pairing Non-Degeneracy (`∀ P ≠ 0, e_{17}(P, φ P) ≠ 1`) over ANY `Field F`. -/
theorem j0_e17_weil_pairing_verheul_distortion {F : Type*} [Field F]
    (ζ : F) (hζ17 : ζ ^ 17 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 17 → ζ ^ k ≠ 1) :
    (∀ P Q R : E17, e17 ζ (P + Q) R = e17 ζ P R * e17 ζ Q R ∧
                    e17 ζ P (Q + R) = e17 ζ P Q * e17 ζ P R) ∧
    (∀ P Q : E17, e17 ζ P P = 1 ∧ e17 ζ Q P = (e17 ζ P Q)⁻¹) ∧
    (∀ P : E17, (∀ Q : E17, e17 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E17, e17 ζ (phi17 P) Q = e17 ζ P (phi17Bar Q) ∧ e17 ζ (phi17 P) (phi17 Q) = e17 ζ P Q) ∧
    (∀ P : E17, symp17 P (phi17 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2) ∧
    (∀ P : E17, P ≠ (0, 0) → e17 ζ P (phi17 P) ≠ 1) := by
  have hpow0 : ∀ z : ZMod 17, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  have hself : ∀ P : E17, symp17 P (phi17 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2 := fun P => by
    unfold symp17 phi17; ring
  refine ⟨?_, ?_, ?_, ?_, hself, ?_⟩
  · intro P Q R
    constructor
    · unfold e17
      have hs : symp17 (P + Q) R = symp17 P R + symp17 Q R := by
        unfold symp17; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod17 ζ hζ17]
    · unfold e17
      have hs : symp17 P (Q + R) = symp17 P Q + symp17 P R := by
        unfold symp17; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod17 ζ hζ17]
  · intro P Q
    constructor
    · unfold e17 symp17
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e17
      have hs : symp17 Q P = -symp17 P Q := by unfold symp17; ring
      rw [hs, ζ_pow_neg_zmod17 ζ hζ17]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e17, symp17] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e17, symp17] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e17 symp17 phi17 phi17Bar; congr 2; ring
    · unfold e17 symp17 phi17; congr 2; ring
  · intro P hP0 he1
    have h0 : symp17 P (phi17 P) = 0 := hpow0 _ he1
    rw [hself P] at h0
    rcases zmod17_norm_ne_zero P.1 P.2 h0 with ⟨h1, h2⟩
    exact hP0 (Prod.ext h1 h2)

end B47D_1
