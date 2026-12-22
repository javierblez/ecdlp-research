import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B46D_2

abbrev E19 := ZMod 19 × ZMod 19

def phi19 (P : E19) : E19 := (-P.2, P.1 - P.2)
def phi19Bar (P : E19) : E19 := (P.2 - P.1, -P.1)
def psi19a (P : E19) : E19 := (5 * P.1 - 2 * P.2, 2 * P.1 + 3 * P.2)
def psi19b (P : E19) : E19 := (3 * P.1 + 2 * P.2, -2 * P.1 + 5 * P.2)
def symp19 (P Q : E19) : ZMod 19 := P.1 * Q.2 - P.2 * Q.1

def e19 {F : Type*} [Field F] (ζ : F) (P Q : E19) : F :=
  ζ ^ (symp19 P Q).val

private theorem ζ_pow_add_zmod19 {F : Type*} [Field F] (ζ : F) (hζ19 : ζ ^ 19 = 1) (x y : ZMod 19) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 19 * ((x.val + y.val) / 19) + (x.val + y.val) % 19 = x.val + y.val := Nat.div_add_mod _ 19
  calc ζ ^ ((x.val + y.val) % 19)
      = ζ ^ ((x.val + y.val) % 19) * (ζ ^ 19) ^ ((x.val + y.val) / 19) := by rw [hζ19, one_pow, mul_one]
    _ = ζ ^ (19 * ((x.val + y.val) / 19) + (x.val + y.val) % 19) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod19 {F : Type*} [Field F] (ζ : F) (hζ19 : ζ ^ 19 = 1) (x : ZMod 19) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod19 ζ hζ19, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod19_mul_eq_zero : ∀ u v : ZMod 19, u * v = 0 → u = 0 ∨ v = 0 := by
  decide

private theorem zmod19_neg4_mul_ne : ∀ a c : ZMod 19, a ≠ 0 → c ≠ 0 → (-4 : ZMod 19) * a * c ≠ 0 := by
  decide

private theorem e19_ker_a_iff (P : E19) : psi19a P = (0, 0) ↔ P.2 = 12 * P.1 := by
  have h19 : (19 : ZMod 19) = 0 := rfl
  constructor
  · intro h
    have h1 : 5 * P.1 - 2 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 12 * P.1 - 10 * (5 * P.1 - 2 * P.2) + (19 : ZMod 19) * (2 * P.1 - P.2) := by ring
      _ = 12 * P.1 - 10 * 0 + 0 * (2 * P.1 - P.2) := by rw [h1, h19]
      _ = 12 * P.1 := by ring
  · intro h
    unfold psi19a
    apply Prod.ext
    · dsimp only; rw [h]
      calc 5 * P.1 - 2 * (12 * P.1) = -((19 : ZMod 19) * P.1) := by ring
        _ = 0 := by rw [h19, zero_mul, neg_zero]
    · dsimp only; rw [h]
      calc 2 * P.1 + 3 * (12 * P.1) = 2 * (19 : ZMod 19) * P.1 := by ring
        _ = 0 := by rw [h19]; ring

private theorem e19_ker_b_iff (P : E19) : psi19b P = (0, 0) ↔ P.2 = 8 * P.1 := by
  have h19 : (19 : ZMod 19) = 0 := rfl
  constructor
  · intro h
    have h1 : 3 * P.1 + 2 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 8 * P.1 + 10 * (3 * P.1 + 2 * P.2) - (19 : ZMod 19) * (2 * P.1 + P.2) := by ring
      _ = 8 * P.1 + 10 * 0 - 0 * (2 * P.1 + P.2) := by rw [h1, h19]
      _ = 8 * P.1 := by ring
  · intro h
    unfold psi19b
    apply Prod.ext
    · dsimp only; rw [h]
      calc 3 * P.1 + 2 * (8 * P.1) = (19 : ZMod 19) * P.1 := by ring
        _ = 0 := by rw [h19, zero_mul]
    · dsimp only; rw [h]
      calc -2 * P.1 + 5 * (8 * P.1) = 2 * (19 : ZMod 19) * P.1 := by ring
        _ = 0 := by rw [h19]; ring

/-- `j = 0` Split-Prime `E[19]` Symplectic Weil Pairing `e_{19}`, CM Eigenspace Lagrangian Isotropy &
    Exact Self-Pairing Vanishing Dichotomy `e_{19}(P, φ P) = 1 ↔ P ∈ ker([5 + 2ω]) ∪ ker([3 - 2ω])`. -/
theorem j0_e19_weil_pairing_self_pairing_dichotomy {F : Type*} [Field F]
    (ζ : F) (hζ19 : ζ ^ 19 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 19 → ζ ^ k ≠ 1) :
    (∀ P Q R : E19, e19 ζ (P + Q) R = e19 ζ P R * e19 ζ Q R ∧
                    e19 ζ P (Q + R) = e19 ζ P Q * e19 ζ P R) ∧
    (∀ P Q : E19, e19 ζ P P = 1 ∧ e19 ζ Q P = (e19 ζ P Q)⁻¹) ∧
    (∀ P : E19, (∀ Q : E19, e19 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E19, e19 ζ (phi19 P) Q = e19 ζ P (phi19Bar Q) ∧ e19 ζ (phi19 P) (phi19 Q) = e19 ζ P Q) ∧
    (∀ P Q : E19, psi19a P = (0, 0) → psi19a Q = (0, 0) → e19 ζ P Q = 1) ∧
    (∀ P Q : E19, psi19b P = (0, 0) → psi19b Q = (0, 0) → e19 ζ P Q = 1) ∧
    (∀ P Q : E19, psi19a P = (0, 0) → P ≠ (0, 0) → psi19b Q = (0, 0) → Q ≠ (0, 0) → e19 ζ P Q ≠ 1) ∧
    (∀ P : E19, e19 ζ P (phi19 P) = 1 ↔ psi19a P = (0, 0) ∨ psi19b P = (0, 0)) := by
  have hpow0 : ∀ z : ZMod 19, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R
    constructor
    · unfold e19
      have hs : symp19 (P + Q) R = symp19 P R + symp19 Q R := by
        unfold symp19; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod19 ζ hζ19]
    · unfold e19
      have hs : symp19 P (Q + R) = symp19 P Q + symp19 P R := by
        unfold symp19; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod19 ζ hζ19]
  · intro P Q
    constructor
    · unfold e19 symp19
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e19
      have hs : symp19 Q P = -symp19 P Q := by unfold symp19; ring
      rw [hs, ζ_pow_neg_zmod19 ζ hζ19]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e19, symp19] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e19, symp19] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e19 symp19 phi19 phi19Bar; congr 2; ring
    · unfold e19 symp19 phi19; congr 2; ring
  · intro P Q hP hQ
    unfold e19 symp19
    rw [(e19_ker_a_iff P).mp hP, (e19_ker_a_iff Q).mp hQ]
    have : P.1 * (12 * Q.1) - 12 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hP hQ
    unfold e19 symp19
    rw [(e19_ker_b_iff P).mp hP, (e19_ker_b_iff Q).mp hQ]
    have : P.1 * (8 * Q.1) - 8 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hPa hP0 hQb hQ0 he1
    have hP2 := (e19_ker_a_iff P).mp hPa
    have hQ2 := (e19_ker_b_iff Q).mp hQb
    have ha : P.1 ≠ 0 := fun h0 => hP0 (Prod.ext h0 (by rw [hP2, h0]; ring))
    have hc : Q.1 ≠ 0 := fun h0 => hQ0 (Prod.ext h0 (by rw [hQ2, h0]; ring))
    have h0 : symp19 P Q = 0 := hpow0 _ he1
    unfold symp19 at h0; rw [hP2, hQ2] at h0
    have hs : P.1 * (8 * Q.1) - 12 * P.1 * Q.1 = (-4 : ZMod 19) * P.1 * Q.1 := by ring
    rw [hs] at h0
    exact zmod19_neg4_mul_ne P.1 Q.1 ha hc h0
  · intro P
    have h19 : (19 : ZMod 19) = 0 := rfl
    have hfac : symp19 P (phi19 P) = (P.2 - 12 * P.1) * (P.2 - 8 * P.1) := by
      unfold symp19 phi19
      calc P.1 * (P.1 - P.2) - P.2 * -P.2
          = (P.2 - 12 * P.1) * (P.2 - 8 * P.1) + (19 : ZMod 19) * (P.1 * P.2 - 5 * P.1 ^ 2) := by ring
        _ = (P.2 - 12 * P.1) * (P.2 - 8 * P.1) := by rw [h19, zero_mul, add_zero]
    constructor
    · intro he1
      have h0 : symp19 P (phi19 P) = 0 := hpow0 _ he1
      rw [hfac] at h0
      rcases zmod19_mul_eq_zero _ _ h0 with ha | hb
      · left; exact (e19_ker_a_iff P).mpr (sub_eq_zero.mp ha)
      · right; exact (e19_ker_b_iff P).mpr (sub_eq_zero.mp hb)
    · intro hor
      unfold e19; rw [hfac]
      rcases hor with ha | hb
      · rw [(e19_ker_a_iff P).mp ha]
        have : (12 * P.1 - 12 * P.1) * (12 * P.1 - 8 * P.1) = 0 := by ring
        rw [this]; simp
      · rw [(e19_ker_b_iff P).mp hb]
        have : (8 * P.1 - 12 * P.1) * (8 * P.1 - 8 * P.1) = 0 := by ring
        rw [this]; simp

end B46D_2
