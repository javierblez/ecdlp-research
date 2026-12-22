import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B51D_2

abbrev E67 := ZMod 67 × ZMod 67

def phi67 (P : E67) : E67 := (-P.2, P.1 - P.2)
def phi67Bar (P : E67) : E67 := (P.2 - P.1, -P.1)
def psi67a (P : E67) : E67 := (9 * P.1 - 2 * P.2, 2 * P.1 + 7 * P.2)
def psi67b (P : E67) : E67 := (7 * P.1 + 2 * P.2, -2 * P.1 + 9 * P.2)
def symp67 (P Q : E67) : ZMod 67 := P.1 * Q.2 - P.2 * Q.1

def e67 {F : Type*} [Field F] (ζ : F) (P Q : E67) : F :=
  ζ ^ (symp67 P Q).val

private theorem ζ_pow_add_zmod67 {F : Type*} [Field F] (ζ : F) (hζ67 : ζ ^ 67 = 1) (x y : ZMod 67) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 67 * ((x.val + y.val) / 67) + (x.val + y.val) % 67 = x.val + y.val := Nat.div_add_mod _ 67
  calc ζ ^ ((x.val + y.val) % 67)
      = ζ ^ ((x.val + y.val) % 67) * (ζ ^ 67) ^ ((x.val + y.val) / 67) := by rw [hζ67, one_pow, mul_one]
    _ = ζ ^ (67 * ((x.val + y.val) / 67) + (x.val + y.val) % 67) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod67 {F : Type*} [Field F] (ζ : F) (hζ67 : ζ ^ 67 = 1) (x : ZMod 67) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod67 ζ hζ67, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod67_coprime : ∀ x : ZMod 67, x ≠ 0 → Nat.Coprime x.val 67 := by decide

private theorem zmod67_inv_exists (x : ZMod 67) (hx : x ≠ 0) : ∃ y : ZMod 67, y * x = 1 := by
  have hc := zmod67_coprime x hx
  refine ⟨((Nat.gcdA x.val 67 : ℤ) : ZMod 67), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 67
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 67)) hg
  push_cast at hcast
  have h67 : (67 : ZMod 67) = 0 := rfl
  rw [h67, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod67_mul_eq_zero (u v : ZMod 67) (h : u * v = 0) : u = 0 ∨ v = 0 := by
  by_cases hu : u = 0
  · exact Or.inl hu
  · right
    rcases zmod67_inv_exists u hu with ⟨y, hy⟩
    calc v = (y * u) * v := by rw [hy, one_mul]
      _ = y * (u * v) := by ring
      _ = 0 := by rw [h, mul_zero]

private theorem e67_ker_a_iff (P : E67) : psi67a P = (0, 0) ↔ P.2 = 38 * P.1 := by
  have h67 : (67 : ZMod 67) = 0 := rfl
  constructor
  · intro h
    have h1 : 9 * P.1 - 2 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 38 * P.1 - 34 * (9 * P.1 - 2 * P.2) + (67 : ZMod 67) * (4 * P.1 - P.2) := by ring
      _ = 38 * P.1 - 34 * 0 + 0 * (4 * P.1 - P.2) := by rw [h1, h67]
      _ = 38 * P.1 := by ring
  · intro h
    unfold psi67a; apply Prod.ext
    · dsimp only; rw [h]
      calc 9 * P.1 - 2 * (38 * P.1) = -((67 : ZMod 67) * P.1) := by ring
        _ = 0 := by rw [h67, zero_mul, neg_zero]
    · dsimp only; rw [h]
      calc 2 * P.1 + 7 * (38 * P.1) = (67 : ZMod 67) * (4 * P.1) := by ring
        _ = 0 := by rw [h67, zero_mul]

private theorem e67_ker_b_iff (P : E67) : psi67b P = (0, 0) ↔ P.2 = 30 * P.1 := by
  have h67 : (67 : ZMod 67) = 0 := rfl
  constructor
  · intro h
    have h1 : 7 * P.1 + 2 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 30 * P.1 + 34 * (7 * P.1 + 2 * P.2) - (67 : ZMod 67) * (4 * P.1 + P.2) := by ring
      _ = 30 * P.1 + 34 * 0 - 0 * (4 * P.1 + P.2) := by rw [h1, h67]
      _ = 30 * P.1 := by ring
  · intro h
    unfold psi67b; apply Prod.ext
    · dsimp only; rw [h]
      calc 7 * P.1 + 2 * (30 * P.1) = (67 : ZMod 67) * P.1 := by ring
        _ = 0 := by rw [h67, zero_mul]
    · dsimp only; rw [h]
      calc -2 * P.1 + 9 * (30 * P.1) = (67 : ZMod 67) * (4 * P.1) := by ring
        _ = 0 := by rw [h67, zero_mul]

/-- `j = 0` Split-Prime `E[67]` Symplectic Weil Pairing `e_{67}`, CM Eigenspace Lagrangian Isotropy &
    Exact Self-Pairing Vanishing Dichotomy `e_{67}(P, φ P) = 1 ↔ P ∈ ker([9 + 2ω]) ∪ ker([7 - 2ω])`. -/
theorem j0_e67_weil_pairing_self_pairing_dichotomy {F : Type*} [Field F]
    (ζ : F) (hζ67 : ζ ^ 67 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 67 → ζ ^ k ≠ 1) :
    (∀ P Q R : E67, e67 ζ (P + Q) R = e67 ζ P R * e67 ζ Q R ∧
                    e67 ζ P (Q + R) = e67 ζ P Q * e67 ζ P R) ∧
    (∀ P Q : E67, e67 ζ P P = 1 ∧ e67 ζ Q P = (e67 ζ P Q)⁻¹) ∧
    (∀ P : E67, (∀ Q : E67, e67 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E67, e67 ζ (phi67 P) Q = e67 ζ P (phi67Bar Q) ∧ e67 ζ (phi67 P) (phi67 Q) = e67 ζ P Q) ∧
    (∀ P Q : E67, psi67a P = (0, 0) → psi67a Q = (0, 0) → e67 ζ P Q = 1) ∧
    (∀ P Q : E67, psi67b P = (0, 0) → psi67b Q = (0, 0) → e67 ζ P Q = 1) ∧
    (∀ P Q : E67, psi67a P = (0, 0) → P ≠ (0, 0) → psi67b Q = (0, 0) → Q ≠ (0, 0) → e67 ζ P Q ≠ 1) ∧
    (∀ P : E67, e67 ζ P (phi67 P) = 1 ↔ psi67a P = (0, 0) ∨ psi67b P = (0, 0)) := by
  have hpow0 : ∀ z : ZMod 67, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R
    constructor
    · unfold e67
      have hs : symp67 (P + Q) R = symp67 P R + symp67 Q R := by
        unfold symp67; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod67 ζ hζ67]
    · unfold e67
      have hs : symp67 P (Q + R) = symp67 P Q + symp67 P R := by
        unfold symp67; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod67 ζ hζ67]
  · intro P Q
    constructor
    · unfold e67 symp67
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e67
      have hs : symp67 Q P = -symp67 P Q := by unfold symp67; ring
      rw [hs, ζ_pow_neg_zmod67 ζ hζ67]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e67, symp67] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e67, symp67] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e67 symp67 phi67 phi67Bar; congr 2; ring
    · unfold e67 symp67 phi67; congr 2; ring
  · intro P Q hP hQ
    unfold e67 symp67
    rw [(e67_ker_a_iff P).mp hP, (e67_ker_a_iff Q).mp hQ]
    have : P.1 * (38 * Q.1) - 38 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hP hQ
    unfold e67 symp67
    rw [(e67_ker_b_iff P).mp hP, (e67_ker_b_iff Q).mp hQ]
    have : P.1 * (30 * Q.1) - 30 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hPa hP0 hQb hQ0 he1
    have hP2 := (e67_ker_a_iff P).mp hPa
    have hQ2 := (e67_ker_b_iff Q).mp hQb
    have ha : P.1 ≠ 0 := fun h0 => hP0 (Prod.ext h0 (by rw [hP2, h0]; ring))
    have hc : Q.1 ≠ 0 := fun h0 => hQ0 (Prod.ext h0 (by rw [hQ2, h0]; ring))
    have h0 : symp67 P Q = 0 := hpow0 _ he1
    unfold symp67 at h0; rw [hP2, hQ2] at h0
    have hs : P.1 * (30 * Q.1) - 38 * P.1 * Q.1 = (-8 : ZMod 67) * (P.1 * Q.1) := by ring
    rw [hs] at h0
    rcases zmod67_mul_eq_zero _ _ h0 with h8 | hac
    · exact absurd h8 (by decide)
    · rcases zmod67_mul_eq_zero _ _ hac with h1 | h2
      · exact ha h1
      · exact hc h2
  · intro P
    have h67 : (67 : ZMod 67) = 0 := rfl
    have hfac : symp67 P (phi67 P) = (P.2 - 38 * P.1) * (P.2 - 30 * P.1) := by
      unfold symp67 phi67
      calc P.1 * (P.1 - P.2) - P.2 * -P.2
          = (P.2 - 38 * P.1) * (P.2 - 30 * P.1) + (67 : ZMod 67) * (P.1 * P.2 - 17 * P.1 ^ 2) := by ring
        _ = (P.2 - 38 * P.1) * (P.2 - 30 * P.1) := by rw [h67, zero_mul, add_zero]
    constructor
    · intro he1
      have h0 : symp67 P (phi67 P) = 0 := hpow0 _ he1
      rw [hfac] at h0
      rcases zmod67_mul_eq_zero _ _ h0 with ha | hb
      · left; exact (e67_ker_a_iff P).mpr (sub_eq_zero.mp ha)
      · right; exact (e67_ker_b_iff P).mpr (sub_eq_zero.mp hb)
    · intro hor
      unfold e67; rw [hfac]
      rcases hor with ha | hb
      · rw [(e67_ker_a_iff P).mp ha]
        have : (38 * P.1 - 38 * P.1) * (38 * P.1 - 30 * P.1) = 0 := by ring
        rw [this]; simp
      · rw [(e67_ker_b_iff P).mp hb]
        have : (30 * P.1 - 38 * P.1) * (30 * P.1 - 30 * P.1) = 0 := by ring
        rw [this]; simp

end B51D_2
