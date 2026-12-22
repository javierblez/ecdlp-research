import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B49D_2

abbrev E43 := ZMod 43 × ZMod 43

def phi43 (P : E43) : E43 := (-P.2, P.1 - P.2)
def phi43Bar (P : E43) : E43 := (P.2 - P.1, -P.1)
def psi43a (P : E43) : E43 := (7 * P.1 - P.2, P.1 + 6 * P.2)
def psi43b (P : E43) : E43 := (6 * P.1 + P.2, -P.1 + 7 * P.2)
def symp43 (P Q : E43) : ZMod 43 := P.1 * Q.2 - P.2 * Q.1

def e43 {F : Type*} [Field F] (ζ : F) (P Q : E43) : F :=
  ζ ^ (symp43 P Q).val

private theorem ζ_pow_add_zmod43 {F : Type*} [Field F] (ζ : F) (hζ43 : ζ ^ 43 = 1) (x y : ZMod 43) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 43 * ((x.val + y.val) / 43) + (x.val + y.val) % 43 = x.val + y.val := Nat.div_add_mod _ 43
  calc ζ ^ ((x.val + y.val) % 43)
      = ζ ^ ((x.val + y.val) % 43) * (ζ ^ 43) ^ ((x.val + y.val) / 43) := by rw [hζ43, one_pow, mul_one]
    _ = ζ ^ (43 * ((x.val + y.val) / 43) + (x.val + y.val) % 43) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod43 {F : Type*} [Field F] (ζ : F) (hζ43 : ζ ^ 43 = 1) (x : ZMod 43) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod43 ζ hζ43, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod43_coprime : ∀ x : ZMod 43, x ≠ 0 → Nat.Coprime x.val 43 := by decide

private theorem zmod43_inv_exists (x : ZMod 43) (hx : x ≠ 0) : ∃ y : ZMod 43, y * x = 1 := by
  have hc := zmod43_coprime x hx
  refine ⟨((Nat.gcdA x.val 43 : ℤ) : ZMod 43), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 43
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 43)) hg
  push_cast at hcast
  have h43 : (43 : ZMod 43) = 0 := rfl
  rw [h43, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod43_mul_eq_zero (u v : ZMod 43) (h : u * v = 0) : u = 0 ∨ v = 0 := by
  by_cases hu : u = 0
  · exact Or.inl hu
  · right
    rcases zmod43_inv_exists u hu with ⟨y, hy⟩
    calc v = (y * u) * v := by rw [hy, one_mul]
      _ = y * (u * v) := by ring
      _ = 0 := by rw [h, mul_zero]

private theorem e43_ker_a_iff (P : E43) : psi43a P = (0, 0) ↔ P.2 = 7 * P.1 := by
  have h43 : (43 : ZMod 43) = 0 := rfl
  constructor
  · intro h
    have h1 : 7 * P.1 - P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 7 * P.1 - (7 * P.1 - P.2) := by ring
      _ = 7 * P.1 - 0 := by rw [h1]
      _ = 7 * P.1 := by ring
  · intro h
    unfold psi43a; apply Prod.ext
    · dsimp only; rw [h]; ring
    · dsimp only; rw [h]
      calc P.1 + 6 * (7 * P.1) = (43 : ZMod 43) * P.1 := by ring
        _ = 0 := by rw [h43, zero_mul]

private theorem e43_ker_b_iff (P : E43) : psi43b P = (0, 0) ↔ P.2 = -6 * P.1 := by
  have h43 : (43 : ZMod 43) = 0 := rfl
  constructor
  · intro h
    have h1 : 6 * P.1 + P.2 = 0 := congrArg Prod.fst h
    calc P.2 = (6 * P.1 + P.2) - 6 * P.1 := by ring
      _ = 0 - 6 * P.1 := by rw [h1]
      _ = -6 * P.1 := by ring
  · intro h
    unfold psi43b; apply Prod.ext
    · dsimp only; rw [h]; ring
    · dsimp only; rw [h]
      calc -P.1 + 7 * (-6 * P.1) = -((43 : ZMod 43) * P.1) := by ring
        _ = 0 := by rw [h43, zero_mul, neg_zero]

/-- `j = 0` Split-Prime `E[43]` Symplectic Weil Pairing `e_{43}`, CM Eigenspace Lagrangian Isotropy &
    Exact Self-Pairing Vanishing Dichotomy `e_{43}(P, φ P) = 1 ↔ P ∈ ker([7 + ω]) ∪ ker([6 - ω])`. -/
theorem j0_e43_weil_pairing_self_pairing_dichotomy {F : Type*} [Field F]
    (ζ : F) (hζ43 : ζ ^ 43 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 43 → ζ ^ k ≠ 1) :
    (∀ P Q R : E43, e43 ζ (P + Q) R = e43 ζ P R * e43 ζ Q R ∧
                    e43 ζ P (Q + R) = e43 ζ P Q * e43 ζ P R) ∧
    (∀ P Q : E43, e43 ζ P P = 1 ∧ e43 ζ Q P = (e43 ζ P Q)⁻¹) ∧
    (∀ P : E43, (∀ Q : E43, e43 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E43, e43 ζ (phi43 P) Q = e43 ζ P (phi43Bar Q) ∧ e43 ζ (phi43 P) (phi43 Q) = e43 ζ P Q) ∧
    (∀ P Q : E43, psi43a P = (0, 0) → psi43a Q = (0, 0) → e43 ζ P Q = 1) ∧
    (∀ P Q : E43, psi43b P = (0, 0) → psi43b Q = (0, 0) → e43 ζ P Q = 1) ∧
    (∀ P Q : E43, psi43a P = (0, 0) → P ≠ (0, 0) → psi43b Q = (0, 0) → Q ≠ (0, 0) → e43 ζ P Q ≠ 1) ∧
    (∀ P : E43, e43 ζ P (phi43 P) = 1 ↔ psi43a P = (0, 0) ∨ psi43b P = (0, 0)) := by
  have hpow0 : ∀ z : ZMod 43, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R
    constructor
    · unfold e43
      have hs : symp43 (P + Q) R = symp43 P R + symp43 Q R := by
        unfold symp43; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod43 ζ hζ43]
    · unfold e43
      have hs : symp43 P (Q + R) = symp43 P Q + symp43 P R := by
        unfold symp43; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod43 ζ hζ43]
  · intro P Q
    constructor
    · unfold e43 symp43
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e43
      have hs : symp43 Q P = -symp43 P Q := by unfold symp43; ring
      rw [hs, ζ_pow_neg_zmod43 ζ hζ43]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e43, symp43] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e43, symp43] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e43 symp43 phi43 phi43Bar; congr 2; ring
    · unfold e43 symp43 phi43; congr 2; ring
  · intro P Q hP hQ
    unfold e43 symp43
    rw [(e43_ker_a_iff P).mp hP, (e43_ker_a_iff Q).mp hQ]
    have : P.1 * (7 * Q.1) - 7 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hP hQ
    unfold e43 symp43
    rw [(e43_ker_b_iff P).mp hP, (e43_ker_b_iff Q).mp hQ]
    have : P.1 * (-6 * Q.1) - -6 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hPa hP0 hQb hQ0 he1
    have hP2 := (e43_ker_a_iff P).mp hPa
    have hQ2 := (e43_ker_b_iff Q).mp hQb
    have ha : P.1 ≠ 0 := fun h0 => hP0 (Prod.ext h0 (by rw [hP2, h0]; ring))
    have hc : Q.1 ≠ 0 := fun h0 => hQ0 (Prod.ext h0 (by rw [hQ2, h0]; ring))
    have h0 : symp43 P Q = 0 := hpow0 _ he1
    unfold symp43 at h0; rw [hP2, hQ2] at h0
    have hs : P.1 * (-6 * Q.1) - 7 * P.1 * Q.1 = (-13 : ZMod 43) * (P.1 * Q.1) := by ring
    rw [hs] at h0
    rcases zmod43_mul_eq_zero _ _ h0 with h13 | hac
    · exact absurd h13 (by decide)
    · rcases zmod43_mul_eq_zero _ _ hac with h1 | h2
      · exact ha h1
      · exact hc h2
  · intro P
    have h43 : (43 : ZMod 43) = 0 := rfl
    have hfac : symp43 P (phi43 P) = (P.2 - 7 * P.1) * (P.2 + 6 * P.1) := by
      unfold symp43 phi43
      calc P.1 * (P.1 - P.2) - P.2 * -P.2
          = (P.2 - 7 * P.1) * (P.2 + 6 * P.1) + (43 : ZMod 43) * P.1 ^ 2 := by ring
        _ = (P.2 - 7 * P.1) * (P.2 + 6 * P.1) := by rw [h43, zero_mul, add_zero]
    constructor
    · intro he1
      have h0 : symp43 P (phi43 P) = 0 := hpow0 _ he1
      rw [hfac] at h0
      rcases zmod43_mul_eq_zero _ _ h0 with ha | hb
      · left; exact (e43_ker_a_iff P).mpr (sub_eq_zero.mp ha)
      · right; exact (e43_ker_b_iff P).mpr (by
          calc P.2 = (P.2 + 6 * P.1) - 6 * P.1 := by ring
            _ = 0 - 6 * P.1 := by rw [hb]
            _ = -6 * P.1 := by ring)
    · intro hor
      unfold e43; rw [hfac]
      rcases hor with ha | hb
      · rw [(e43_ker_a_iff P).mp ha]
        have : (7 * P.1 - 7 * P.1) * (7 * P.1 + 6 * P.1) = 0 := by ring
        rw [this]; simp
      · rw [(e43_ker_b_iff P).mp hb]
        have : (-6 * P.1 - 7 * P.1) * (-6 * P.1 + 6 * P.1) = 0 := by ring
        rw [this]; simp

end B49D_2
