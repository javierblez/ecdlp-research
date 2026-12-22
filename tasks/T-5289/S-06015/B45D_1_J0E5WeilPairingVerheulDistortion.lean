import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B45D_1

abbrev E5 := ZMod 5 × ZMod 5

def phi5 (P : E5) : E5 := (-P.2, P.1 - P.2)
def phi5Bar (P : E5) : E5 := (P.2 - P.1, -P.1)
def symp5 (P Q : E5) : ZMod 5 := P.1 * Q.2 - P.2 * Q.1

def e5 {F : Type*} [Field F] (ζ : F) (P Q : E5) : F :=
  ζ ^ (symp5 P Q).val

private theorem ζ_pow_add_zmod5 {F : Type*} [Field F] (ζ : F) (hζ5 : ζ ^ 5 = 1) (x y : ZMod 5) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 5 * ((x.val + y.val) / 5) + (x.val + y.val) % 5 = x.val + y.val := Nat.div_add_mod _ 5
  calc ζ ^ ((x.val + y.val) % 5)
      = ζ ^ ((x.val + y.val) % 5) * (ζ ^ 5) ^ ((x.val + y.val) / 5) := by rw [hζ5, one_pow, mul_one]
    _ = ζ ^ (5 * ((x.val + y.val) / 5) + (x.val + y.val) % 5) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod5 {F : Type*} [Field F] (ζ : F) (hζ5 : ζ ^ 5 = 1) (x : ZMod 5) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod5 ζ hζ5, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod5_norm_ne_zero : ∀ a b : ZMod 5, a ^ 2 - a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide

/-- `j = 0` Inert-Prime `E[5]` Symplectic Weil Pairing `e_5`, CM Adjointness & Universal Verheul
    Distortion-Map Self-Pairing Non-Degeneracy (`∀ P ≠ 0, e_5(P, φ P) ≠ 1`) over ANY `Field F`. -/
theorem j0_e5_weil_pairing_verheul_distortion {F : Type*} [Field F]
    (ζ : F) (hζ5 : ζ ^ 5 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 5 → ζ ^ k ≠ 1) :
    (∀ P Q R : E5, e5 ζ (P + Q) R = e5 ζ P R * e5 ζ Q R ∧
                   e5 ζ P (Q + R) = e5 ζ P Q * e5 ζ P R) ∧
    (∀ P Q : E5, e5 ζ P P = 1 ∧ e5 ζ Q P = (e5 ζ P Q)⁻¹) ∧
    (∀ P : E5, (∀ Q : E5, e5 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E5, e5 ζ (phi5 P) Q = e5 ζ P (phi5Bar Q) ∧ e5 ζ (phi5 P) (phi5 Q) = e5 ζ P Q) ∧
    (∀ P : E5, symp5 P (phi5 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2) ∧
    (∀ P : E5, P ≠ (0, 0) → e5 ζ P (phi5 P) ≠ 1) := by
  have hpow0 : ∀ z : ZMod 5, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  have hself : ∀ P : E5, symp5 P (phi5 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2 := fun P => by
    unfold symp5 phi5; ring
  refine ⟨?_, ?_, ?_, ?_, hself, ?_⟩
  · intro P Q R
    constructor
    · unfold e5
      have hs : symp5 (P + Q) R = symp5 P R + symp5 Q R := by
        unfold symp5; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod5 ζ hζ5]
    · unfold e5
      have hs : symp5 P (Q + R) = symp5 P Q + symp5 P R := by
        unfold symp5; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod5 ζ hζ5]
  · intro P Q
    constructor
    · unfold e5 symp5
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e5
      have hs : symp5 Q P = -symp5 P Q := by unfold symp5; ring
      rw [hs, ζ_pow_neg_zmod5 ζ hζ5]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e5, symp5] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e5, symp5] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e5 symp5 phi5 phi5Bar; congr 2; ring
    · unfold e5 symp5 phi5; congr 2; ring
  · intro P hP0 he1
    have h0 : symp5 P (phi5 P) = 0 := hpow0 _ he1
    rw [hself P] at h0
    rcases zmod5_norm_ne_zero P.1 P.2 h0 with ⟨h1, h2⟩
    exact hP0 (Prod.ext h1 h2)

end B45D_1
