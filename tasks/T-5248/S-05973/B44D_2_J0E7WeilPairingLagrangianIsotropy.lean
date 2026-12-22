import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B44D_2

abbrev E7 := ZMod 7 × ZMod 7

def phi7 (P : E7) : E7 := (-P.2, P.1 - P.2)
def phi7Bar (P : E7) : E7 := (P.2 - P.1, -P.1)
def psi7a (P : E7) : E7 := (2 * P.1 + P.2, -P.1 + 3 * P.2)
def psi7b (P : E7) : E7 := (3 * P.1 - P.2, P.1 + 2 * P.2)
def symp7 (P Q : E7) : ZMod 7 := P.1 * Q.2 - P.2 * Q.1

def e7 {F : Type*} [Field F] (ζ : F) (P Q : E7) : F :=
  ζ ^ (symp7 P Q).val

private theorem ζ_pow_add_zmod7 {F : Type*} [Field F] (ζ : F) (hζ7 : ζ ^ 7 = 1) (x y : ZMod 7) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 7 * ((x.val + y.val) / 7) + (x.val + y.val) % 7 = x.val + y.val := Nat.div_add_mod _ 7
  calc ζ ^ ((x.val + y.val) % 7)
      = ζ ^ ((x.val + y.val) % 7) * (ζ ^ 7) ^ ((x.val + y.val) / 7) := by rw [hζ7, one_pow, mul_one]
    _ = ζ ^ (7 * ((x.val + y.val) / 7) + (x.val + y.val) % 7) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod7 {F : Type*} [Field F] (ζ : F) (hζ7 : ζ ^ 7 = 1) (x : ZMod 7) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod7 ζ hζ7, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod7_5mul_ne_zero : ∀ a c : ZMod 7, a ≠ 0 → c ≠ 0 → 5 * a * c ≠ 0 := by
  decide

private theorem e7_ker_a_eq (P : E7) (hP : psi7a P = (0, 0)) : P.2 = -2 * P.1 := by
  have h1 : 2 * P.1 + P.2 = 0 := congrArg Prod.fst hP
  calc P.2 = (2 * P.1 + P.2) - 2 * P.1 := by ring
    _ = 0 - 2 * P.1 := by rw [h1]
    _ = -2 * P.1 := by ring

private theorem e7_ker_b_eq (P : E7) (hP : psi7b P = (0, 0)) : P.2 = 3 * P.1 := by
  have h1 : 3 * P.1 - P.2 = 0 := congrArg Prod.fst hP
  calc P.2 = 3 * P.1 - (3 * P.1 - P.2) := by ring
    _ = 3 * P.1 - 0 := by rw [h1]
    _ = 3 * P.1 := by ring

private theorem e7_ker_a_iso (P Q : E7) (hP : psi7a P = (0, 0)) (hQ : psi7a Q = (0, 0)) :
    symp7 P Q = 0 := by
  unfold symp7; rw [e7_ker_a_eq P hP, e7_ker_a_eq Q hQ]; ring

private theorem e7_ker_b_iso (P Q : E7) (hP : psi7b P = (0, 0)) (hQ : psi7b Q = (0, 0)) :
    symp7 P Q = 0 := by
  unfold symp7; rw [e7_ker_b_eq P hP, e7_ker_b_eq Q hQ]; ring

private theorem e7_cross_nondeg (P Q : E7) (hP : psi7a P = (0, 0)) (hP0 : P ≠ (0, 0))
    (hQ : psi7b Q = (0, 0)) (hQ0 : Q ≠ (0, 0)) : symp7 P Q ≠ 0 := by
  have hP2 := e7_ker_a_eq P hP
  have hQ2 := e7_ker_b_eq Q hQ
  have ha : P.1 ≠ 0 := fun h0 => hP0 (Prod.ext h0 (by rw [hP2, h0]; ring))
  have hc : Q.1 ≠ 0 := fun h0 => hQ0 (Prod.ext h0 (by rw [hQ2, h0]; ring))
  unfold symp7; rw [hP2, hQ2]
  have hs : P.1 * (3 * Q.1) - -2 * P.1 * Q.1 = 5 * P.1 * Q.1 := by ring
  rw [hs]; exact zmod7_5mul_ne_zero P.1 Q.1 ha hc

/-- `j = 0` Split-Prime `E[7]` Symplectic Weil Pairing `e_7`, CM Adjointness & Exact Lagrangian
    Isotropy of Both Split CM Eigenspaces `ker([2 - ω])` and `ker([3 + ω])` over ANY `Field F`. -/
theorem j0_e7_weil_pairing_lagrangian_isotropy {F : Type*} [Field F]
    (ζ : F) (hζ7 : ζ ^ 7 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 7 → ζ ^ k ≠ 1) :
    (∀ P Q R : E7, e7 ζ (P + Q) R = e7 ζ P R * e7 ζ Q R ∧
                   e7 ζ P (Q + R) = e7 ζ P Q * e7 ζ P R) ∧
    (∀ P Q : E7, e7 ζ P P = 1 ∧ e7 ζ Q P = (e7 ζ P Q)⁻¹) ∧
    (∀ P : E7, (∀ Q : E7, e7 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E7, e7 ζ (phi7 P) Q = e7 ζ P (phi7Bar Q) ∧ e7 ζ (phi7 P) (phi7 Q) = e7 ζ P Q) ∧
    (∀ P Q : E7, psi7a P = (0, 0) → psi7a Q = (0, 0) → e7 ζ P Q = 1) ∧
    (∀ P Q : E7, psi7b P = (0, 0) → psi7b Q = (0, 0) → e7 ζ P Q = 1) ∧
    (∀ P Q : E7, psi7a P = (0, 0) → P ≠ (0, 0) → psi7b Q = (0, 0) → Q ≠ (0, 0) → e7 ζ P Q ≠ 1) := by
  have hpow0 : ∀ z : ZMod 7, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R
    constructor
    · unfold e7
      have hs : symp7 (P + Q) R = symp7 P R + symp7 Q R := by
        unfold symp7; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod7 ζ hζ7]
    · unfold e7
      have hs : symp7 P (Q + R) = symp7 P Q + symp7 P R := by
        unfold symp7; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod7 ζ hζ7]
  · intro P Q
    constructor
    · unfold e7 symp7
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e7
      have hs : symp7 Q P = -symp7 P Q := by unfold symp7; ring
      rw [hs, ζ_pow_neg_zmod7 ζ hζ7]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e7, symp7] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e7, symp7] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e7 symp7 phi7 phi7Bar; congr 2; ring
    · unfold e7 symp7 phi7; congr 2; ring
  · intro P Q hP hQ
    unfold e7; rw [e7_ker_a_iso P Q hP hQ]; simp
  · intro P Q hP hQ
    unfold e7; rw [e7_ker_b_iso P Q hP hQ]; simp
  · intro P Q hPa hP0 hQb hQ0 he1
    exact e7_cross_nondeg P Q hPa hP0 hQb hQ0 (hpow0 (symp7 P Q) he1)

end B44D_2
