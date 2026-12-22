import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B45D_2

abbrev E13 := ZMod 13 × ZMod 13

def phi13 (P : E13) : E13 := (-P.2, P.1 - P.2)
def phi13Bar (P : E13) : E13 := (P.2 - P.1, -P.1)
def psi13a (P : E13) : E13 := (4 * P.1 - P.2, P.1 + 3 * P.2)
def psi13b (P : E13) : E13 := (3 * P.1 + P.2, -P.1 + 4 * P.2)
def symp13 (P Q : E13) : ZMod 13 := P.1 * Q.2 - P.2 * Q.1

def e13 {F : Type*} [Field F] (ζ : F) (P Q : E13) : F :=
  ζ ^ (symp13 P Q).val

private theorem ζ_pow_add_zmod13 {F : Type*} [Field F] (ζ : F) (hζ13 : ζ ^ 13 = 1) (x y : ZMod 13) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 13 * ((x.val + y.val) / 13) + (x.val + y.val) % 13 = x.val + y.val := Nat.div_add_mod _ 13
  calc ζ ^ ((x.val + y.val) % 13)
      = ζ ^ ((x.val + y.val) % 13) * (ζ ^ 13) ^ ((x.val + y.val) / 13) := by rw [hζ13, one_pow, mul_one]
    _ = ζ ^ (13 * ((x.val + y.val) / 13) + (x.val + y.val) % 13) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod13 {F : Type*} [Field F] (ζ : F) (hζ13 : ζ ^ 13 = 1) (x : ZMod 13) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod13 ζ hζ13, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod13_mul_eq_zero : ∀ u v : ZMod 13, u * v = 0 → u = 0 ∨ v = 0 := by
  decide

private theorem zmod13_neg7_mul_ne : ∀ a c : ZMod 13, a ≠ 0 → c ≠ 0 → (-7 : ZMod 13) * a * c ≠ 0 := by
  decide

private theorem e13_ker_a_iff (P : E13) : psi13a P = (0, 0) ↔ P.2 = 4 * P.1 := by
  constructor
  · intro h
    have h1 : 4 * P.1 - P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 4 * P.1 - (4 * P.1 - P.2) := by ring
      _ = 4 * P.1 - 0 := by rw [h1]
      _ = 4 * P.1 := by ring
  · intro h
    unfold psi13a
    apply Prod.ext
    · dsimp only; rw [h]; ring
    · dsimp only; rw [h]
      have h13 : (13 : ZMod 13) = 0 := rfl
      calc P.1 + 3 * (4 * P.1) = (13 : ZMod 13) * P.1 := by ring
        _ = 0 := by rw [h13, zero_mul]

private theorem e13_ker_b_iff (P : E13) : psi13b P = (0, 0) ↔ P.2 = -3 * P.1 := by
  constructor
  · intro h
    have h1 : 3 * P.1 + P.2 = 0 := congrArg Prod.fst h
    calc P.2 = (3 * P.1 + P.2) - 3 * P.1 := by ring
      _ = 0 - 3 * P.1 := by rw [h1]
      _ = -3 * P.1 := by ring
  · intro h
    unfold psi13b
    apply Prod.ext
    · dsimp only; rw [h]; ring
    · dsimp only; rw [h]
      have h13 : (13 : ZMod 13) = 0 := rfl
      calc -P.1 + 4 * (-3 * P.1) = -((13 : ZMod 13) * P.1) := by ring
        _ = 0 := by rw [h13, zero_mul, neg_zero]

/-- `j = 0` Split-Prime `E[13]` Symplectic Weil Pairing `e_{13}`, CM Eigenspace Lagrangian Isotropy &
    Exact Self-Pairing Vanishing Dichotomy `e_{13}(P, φ P) = 1 ↔ P ∈ ker([4 + ω]) ∪ ker([3 - ω])`. -/
theorem j0_e13_weil_pairing_self_pairing_dichotomy {F : Type*} [Field F]
    (ζ : F) (hζ13 : ζ ^ 13 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 13 → ζ ^ k ≠ 1) :
    (∀ P Q R : E13, e13 ζ (P + Q) R = e13 ζ P R * e13 ζ Q R ∧
                    e13 ζ P (Q + R) = e13 ζ P Q * e13 ζ P R) ∧
    (∀ P Q : E13, e13 ζ P P = 1 ∧ e13 ζ Q P = (e13 ζ P Q)⁻¹) ∧
    (∀ P : E13, (∀ Q : E13, e13 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E13, e13 ζ (phi13 P) Q = e13 ζ P (phi13Bar Q) ∧ e13 ζ (phi13 P) (phi13 Q) = e13 ζ P Q) ∧
    (∀ P Q : E13, psi13a P = (0, 0) → psi13a Q = (0, 0) → e13 ζ P Q = 1) ∧
    (∀ P Q : E13, psi13b P = (0, 0) → psi13b Q = (0, 0) → e13 ζ P Q = 1) ∧
    (∀ P Q : E13, psi13a P = (0, 0) → P ≠ (0, 0) → psi13b Q = (0, 0) → Q ≠ (0, 0) → e13 ζ P Q ≠ 1) ∧
    (∀ P : E13, e13 ζ P (phi13 P) = 1 ↔ psi13a P = (0, 0) ∨ psi13b P = (0, 0)) := by
  have hpow0 : ∀ z : ZMod 13, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R
    constructor
    · unfold e13
      have hs : symp13 (P + Q) R = symp13 P R + symp13 Q R := by
        unfold symp13; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod13 ζ hζ13]
    · unfold e13
      have hs : symp13 P (Q + R) = symp13 P Q + symp13 P R := by
        unfold symp13; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod13 ζ hζ13]
  · intro P Q
    constructor
    · unfold e13 symp13
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e13
      have hs : symp13 Q P = -symp13 P Q := by unfold symp13; ring
      rw [hs, ζ_pow_neg_zmod13 ζ hζ13]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e13, symp13] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e13, symp13] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e13 symp13 phi13 phi13Bar; congr 2; ring
    · unfold e13 symp13 phi13; congr 2; ring
  · intro P Q hP hQ
    unfold e13 symp13
    rw [(e13_ker_a_iff P).mp hP, (e13_ker_a_iff Q).mp hQ]
    have : P.1 * (4 * Q.1) - 4 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hP hQ
    unfold e13 symp13
    rw [(e13_ker_b_iff P).mp hP, (e13_ker_b_iff Q).mp hQ]
    have : P.1 * (-3 * Q.1) - -3 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hPa hP0 hQb hQ0 he1
    have hP2 := (e13_ker_a_iff P).mp hPa
    have hQ2 := (e13_ker_b_iff Q).mp hQb
    have ha : P.1 ≠ 0 := fun h0 => hP0 (Prod.ext h0 (by rw [hP2, h0]; ring))
    have hc : Q.1 ≠ 0 := fun h0 => hQ0 (Prod.ext h0 (by rw [hQ2, h0]; ring))
    have h0 : symp13 P Q = 0 := hpow0 _ he1
    unfold symp13 at h0; rw [hP2, hQ2] at h0
    have hs : P.1 * (-3 * Q.1) - 4 * P.1 * Q.1 = (-7 : ZMod 13) * P.1 * Q.1 := by ring
    rw [hs] at h0
    exact zmod13_neg7_mul_ne P.1 Q.1 ha hc h0
  · intro P
    have hfac : symp13 P (phi13 P) = (P.2 - 4 * P.1) * (P.2 + 3 * P.1) := by
      unfold symp13 phi13
      have h13 : (13 : ZMod 13) = 0 := rfl
      calc P.1 * (P.1 - P.2) - P.2 * -P.2
          = (P.2 - 4 * P.1) * (P.2 + 3 * P.1) + (13 : ZMod 13) * P.1 ^ 2 := by ring
        _ = (P.2 - 4 * P.1) * (P.2 + 3 * P.1) := by rw [h13, zero_mul, add_zero]
    constructor
    · intro he1
      have h0 : symp13 P (phi13 P) = 0 := hpow0 _ he1
      rw [hfac] at h0
      rcases zmod13_mul_eq_zero _ _ h0 with ha | hb
      · left; exact (e13_ker_a_iff P).mpr (sub_eq_zero.mp ha)
      · right; exact (e13_ker_b_iff P).mpr (by
          calc P.2 = (P.2 + 3 * P.1) - 3 * P.1 := by ring
            _ = 0 - 3 * P.1 := by rw [hb]
            _ = -3 * P.1 := by ring)
    · intro hor
      unfold e13; rw [hfac]
      rcases hor with ha | hb
      · rw [(e13_ker_a_iff P).mp ha]
        have : (4 * P.1 - 4 * P.1) * (4 * P.1 + 3 * P.1) = 0 := by ring
        rw [this]; simp
      · rw [(e13_ker_b_iff P).mp hb]
        have : (-3 * P.1 - 4 * P.1) * (-3 * P.1 + 3 * P.1) = 0 := by ring
        rw [this]; simp

end B45D_2
