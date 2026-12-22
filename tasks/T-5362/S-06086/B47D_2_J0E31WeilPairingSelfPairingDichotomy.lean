import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B47D_2

abbrev E31 := ZMod 31 × ZMod 31

def phi31 (P : E31) : E31 := (-P.2, P.1 - P.2)
def phi31Bar (P : E31) : E31 := (P.2 - P.1, -P.1)
def psi31a (P : E31) : E31 := (6 * P.1 - P.2, P.1 + 5 * P.2)
def psi31b (P : E31) : E31 := (5 * P.1 + P.2, -P.1 + 6 * P.2)
def symp31 (P Q : E31) : ZMod 31 := P.1 * Q.2 - P.2 * Q.1

def e31 {F : Type*} [Field F] (ζ : F) (P Q : E31) : F :=
  ζ ^ (symp31 P Q).val

private theorem ζ_pow_add_zmod31 {F : Type*} [Field F] (ζ : F) (hζ31 : ζ ^ 31 = 1) (x y : ZMod 31) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 31 * ((x.val + y.val) / 31) + (x.val + y.val) % 31 = x.val + y.val := Nat.div_add_mod _ 31
  calc ζ ^ ((x.val + y.val) % 31)
      = ζ ^ ((x.val + y.val) % 31) * (ζ ^ 31) ^ ((x.val + y.val) / 31) := by rw [hζ31, one_pow, mul_one]
    _ = ζ ^ (31 * ((x.val + y.val) / 31) + (x.val + y.val) % 31) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod31 {F : Type*} [Field F] (ζ : F) (hζ31 : ζ ^ 31 = 1) (x : ZMod 31) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod31 ζ hζ31, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod31_inv_exists : ∀ x : ZMod 31, x ≠ 0 → ∃ y : ZMod 31, y * x = 1 := by
  decide

private theorem zmod31_mul_eq_zero (u v : ZMod 31) (h : u * v = 0) : u = 0 ∨ v = 0 := by
  by_cases hu : u = 0
  · exact Or.inl hu
  · right
    rcases zmod31_inv_exists u hu with ⟨y, hy⟩
    calc v = (y * u) * v := by rw [hy, one_mul]
      _ = y * (u * v) := by ring
      _ = 0 := by rw [h, mul_zero]

private theorem e31_ker_a_iff (P : E31) : psi31a P = (0, 0) ↔ P.2 = 6 * P.1 := by
  have h31 : (31 : ZMod 31) = 0 := rfl
  constructor
  · intro h
    have h1 : 6 * P.1 - P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 6 * P.1 - (6 * P.1 - P.2) := by ring
      _ = 6 * P.1 - 0 := by rw [h1]
      _ = 6 * P.1 := by ring
  · intro h
    unfold psi31a
    apply Prod.ext
    · dsimp only; rw [h]; ring
    · dsimp only; rw [h]
      calc P.1 + 5 * (6 * P.1) = (31 : ZMod 31) * P.1 := by ring
        _ = 0 := by rw [h31, zero_mul]

private theorem e31_ker_b_iff (P : E31) : psi31b P = (0, 0) ↔ P.2 = -5 * P.1 := by
  have h31 : (31 : ZMod 31) = 0 := rfl
  constructor
  · intro h
    have h1 : 5 * P.1 + P.2 = 0 := congrArg Prod.fst h
    calc P.2 = (5 * P.1 + P.2) - 5 * P.1 := by ring
      _ = 0 - 5 * P.1 := by rw [h1]
      _ = -5 * P.1 := by ring
  · intro h
    unfold psi31b
    apply Prod.ext
    · dsimp only; rw [h]; ring
    · dsimp only; rw [h]
      calc -P.1 + 6 * (-5 * P.1) = -((31 : ZMod 31) * P.1) := by ring
        _ = 0 := by rw [h31, zero_mul, neg_zero]

/-- `j = 0` Split-Prime `E[31]` Symplectic Weil Pairing `e_{31}`, CM Eigenspace Lagrangian Isotropy &
    Exact Self-Pairing Vanishing Dichotomy `e_{31}(P, φ P) = 1 ↔ P ∈ ker([6 + ω]) ∪ ker([5 - ω])`. -/
theorem j0_e31_weil_pairing_self_pairing_dichotomy {F : Type*} [Field F]
    (ζ : F) (hζ31 : ζ ^ 31 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 31 → ζ ^ k ≠ 1) :
    (∀ P Q R : E31, e31 ζ (P + Q) R = e31 ζ P R * e31 ζ Q R ∧
                    e31 ζ P (Q + R) = e31 ζ P Q * e31 ζ P R) ∧
    (∀ P Q : E31, e31 ζ P P = 1 ∧ e31 ζ Q P = (e31 ζ P Q)⁻¹) ∧
    (∀ P : E31, (∀ Q : E31, e31 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E31, e31 ζ (phi31 P) Q = e31 ζ P (phi31Bar Q) ∧ e31 ζ (phi31 P) (phi31 Q) = e31 ζ P Q) ∧
    (∀ P Q : E31, psi31a P = (0, 0) → psi31a Q = (0, 0) → e31 ζ P Q = 1) ∧
    (∀ P Q : E31, psi31b P = (0, 0) → psi31b Q = (0, 0) → e31 ζ P Q = 1) ∧
    (∀ P Q : E31, psi31a P = (0, 0) → P ≠ (0, 0) → psi31b Q = (0, 0) → Q ≠ (0, 0) → e31 ζ P Q ≠ 1) ∧
    (∀ P : E31, e31 ζ P (phi31 P) = 1 ↔ psi31a P = (0, 0) ∨ psi31b P = (0, 0)) := by
  have hpow0 : ∀ z : ZMod 31, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R
    constructor
    · unfold e31
      have hs : symp31 (P + Q) R = symp31 P R + symp31 Q R := by
        unfold symp31; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod31 ζ hζ31]
    · unfold e31
      have hs : symp31 P (Q + R) = symp31 P Q + symp31 P R := by
        unfold symp31; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod31 ζ hζ31]
  · intro P Q
    constructor
    · unfold e31 symp31
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e31
      have hs : symp31 Q P = -symp31 P Q := by unfold symp31; ring
      rw [hs, ζ_pow_neg_zmod31 ζ hζ31]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e31, symp31] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e31, symp31] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e31 symp31 phi31 phi31Bar; congr 2; ring
    · unfold e31 symp31 phi31; congr 2; ring
  · intro P Q hP hQ
    unfold e31 symp31
    rw [(e31_ker_a_iff P).mp hP, (e31_ker_a_iff Q).mp hQ]
    have : P.1 * (6 * Q.1) - 6 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hP hQ
    unfold e31 symp31
    rw [(e31_ker_b_iff P).mp hP, (e31_ker_b_iff Q).mp hQ]
    have : P.1 * (-5 * Q.1) - -5 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hPa hP0 hQb hQ0 he1
    have hP2 := (e31_ker_a_iff P).mp hPa
    have hQ2 := (e31_ker_b_iff Q).mp hQb
    have ha : P.1 ≠ 0 := fun h0 => hP0 (Prod.ext h0 (by rw [hP2, h0]; ring))
    have hc : Q.1 ≠ 0 := fun h0 => hQ0 (Prod.ext h0 (by rw [hQ2, h0]; ring))
    have h0 : symp31 P Q = 0 := hpow0 _ he1
    unfold symp31 at h0; rw [hP2, hQ2] at h0
    have hs : P.1 * (-5 * Q.1) - 6 * P.1 * Q.1 = (-11 : ZMod 31) * (P.1 * Q.1) := by ring
    rw [hs] at h0
    rcases zmod31_mul_eq_zero _ _ h0 with h11 | hac
    · exact absurd h11 (by decide)
    · rcases zmod31_mul_eq_zero _ _ hac with h1 | h2
      · exact ha h1
      · exact hc h2
  · intro P
    have h31 : (31 : ZMod 31) = 0 := rfl
    have hfac : symp31 P (phi31 P) = (P.2 - 6 * P.1) * (P.2 + 5 * P.1) := by
      unfold symp31 phi31
      calc P.1 * (P.1 - P.2) - P.2 * -P.2
          = (P.2 - 6 * P.1) * (P.2 + 5 * P.1) + (31 : ZMod 31) * P.1 ^ 2 := by ring
        _ = (P.2 - 6 * P.1) * (P.2 + 5 * P.1) := by rw [h31, zero_mul, add_zero]
    constructor
    · intro he1
      have h0 : symp31 P (phi31 P) = 0 := hpow0 _ he1
      rw [hfac] at h0
      rcases zmod31_mul_eq_zero _ _ h0 with ha | hb
      · left; exact (e31_ker_a_iff P).mpr (sub_eq_zero.mp ha)
      · right; exact (e31_ker_b_iff P).mpr (by
          calc P.2 = (P.2 + 5 * P.1) - 5 * P.1 := by ring
            _ = 0 - 5 * P.1 := by rw [hb]
            _ = -5 * P.1 := by ring)
    · intro hor
      unfold e31; rw [hfac]
      rcases hor with ha | hb
      · rw [(e31_ker_a_iff P).mp ha]
        have : (6 * P.1 - 6 * P.1) * (6 * P.1 + 5 * P.1) = 0 := by ring
        rw [this]; simp
      · rw [(e31_ker_b_iff P).mp hb]
        have : (-5 * P.1 - 6 * P.1) * (-5 * P.1 + 5 * P.1) = 0 := by ring
        rw [this]; simp

end B47D_2
