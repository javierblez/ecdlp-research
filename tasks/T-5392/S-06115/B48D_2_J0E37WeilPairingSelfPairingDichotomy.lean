import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B48D_2

abbrev E37 := ZMod 37 × ZMod 37

def phi37 (P : E37) : E37 := (-P.2, P.1 - P.2)
def phi37Bar (P : E37) : E37 := (P.2 - P.1, -P.1)
def psi37a (P : E37) : E37 := (7 * P.1 - 3 * P.2, 3 * P.1 + 4 * P.2)
def psi37b (P : E37) : E37 := (4 * P.1 + 3 * P.2, -3 * P.1 + 7 * P.2)
def symp37 (P Q : E37) : ZMod 37 := P.1 * Q.2 - P.2 * Q.1

def e37 {F : Type*} [Field F] (ζ : F) (P Q : E37) : F :=
  ζ ^ (symp37 P Q).val

private theorem ζ_pow_add_zmod37 {F : Type*} [Field F] (ζ : F) (hζ37 : ζ ^ 37 = 1) (x y : ZMod 37) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 37 * ((x.val + y.val) / 37) + (x.val + y.val) % 37 = x.val + y.val := Nat.div_add_mod _ 37
  calc ζ ^ ((x.val + y.val) % 37)
      = ζ ^ ((x.val + y.val) % 37) * (ζ ^ 37) ^ ((x.val + y.val) / 37) := by rw [hζ37, one_pow, mul_one]
    _ = ζ ^ (37 * ((x.val + y.val) / 37) + (x.val + y.val) % 37) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod37 {F : Type*} [Field F] (ζ : F) (hζ37 : ζ ^ 37 = 1) (x : ZMod 37) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod37 ζ hζ37, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod37_coprime : ∀ x : ZMod 37, x ≠ 0 → Nat.Coprime x.val 37 := by decide

private theorem zmod37_inv_exists (x : ZMod 37) (hx : x ≠ 0) : ∃ y : ZMod 37, y * x = 1 := by
  have hc := zmod37_coprime x hx
  refine ⟨((Nat.gcdA x.val 37 : ℤ) : ZMod 37), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 37
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 37)) hg
  push_cast at hcast
  have h37 : (37 : ZMod 37) = 0 := rfl
  rw [h37, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod37_mul_eq_zero (u v : ZMod 37) (h : u * v = 0) : u = 0 ∨ v = 0 := by
  by_cases hu : u = 0
  · exact Or.inl hu
  · right
    rcases zmod37_inv_exists u hu with ⟨y, hy⟩
    calc v = (y * u) * v := by rw [hy, one_mul]
      _ = y * (u * v) := by ring
      _ = 0 := by rw [h, mul_zero]

private theorem e37_ker_a_iff (P : E37) : psi37a P = (0, 0) ↔ P.2 = 27 * P.1 := by
  have h37 : (37 : ZMod 37) = 0 := rfl
  constructor
  · intro h
    have h1 : 7 * P.1 - 3 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 27 * P.1 - 25 * (7 * P.1 - 3 * P.2) + (37 : ZMod 37) * (4 * P.1 - 2 * P.2) := by ring
      _ = 27 * P.1 - 25 * 0 + 0 * (4 * P.1 - 2 * P.2) := by rw [h1, h37]
      _ = 27 * P.1 := by ring
  · intro h
    unfold psi37a
    apply Prod.ext
    · dsimp only; rw [h]
      calc 7 * P.1 - 3 * (27 * P.1) = -((37 : ZMod 37) * (2 * P.1)) := by ring
        _ = 0 := by rw [h37, zero_mul, neg_zero]
    · dsimp only; rw [h]
      calc 3 * P.1 + 4 * (27 * P.1) = (37 : ZMod 37) * (3 * P.1) := by ring
        _ = 0 := by rw [h37, zero_mul]

private theorem e37_ker_b_iff (P : E37) : psi37b P = (0, 0) ↔ P.2 = 11 * P.1 := by
  have h37 : (37 : ZMod 37) = 0 := rfl
  constructor
  · intro h
    have h1 : 4 * P.1 + 3 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 11 * P.1 + 25 * (4 * P.1 + 3 * P.2) - (37 : ZMod 37) * (3 * P.1 + 2 * P.2) := by ring
      _ = 11 * P.1 + 25 * 0 - 0 * (3 * P.1 + 2 * P.2) := by rw [h1, h37]
      _ = 11 * P.1 := by ring
  · intro h
    unfold psi37b
    apply Prod.ext
    · dsimp only; rw [h]
      calc 4 * P.1 + 3 * (11 * P.1) = (37 : ZMod 37) * P.1 := by ring
        _ = 0 := by rw [h37, zero_mul]
    · dsimp only; rw [h]
      calc -3 * P.1 + 7 * (11 * P.1) = (37 : ZMod 37) * (2 * P.1) := by ring
        _ = 0 := by rw [h37, zero_mul]

/-- `j = 0` Split-Prime `E[37]` Symplectic Weil Pairing `e_{37}`, CM Eigenspace Lagrangian Isotropy &
    Exact Self-Pairing Vanishing Dichotomy `e_{37}(P, φ P) = 1 ↔ P ∈ ker([7 + 3ω]) ∪ ker([4 - 3ω])`. -/
theorem j0_e37_weil_pairing_self_pairing_dichotomy {F : Type*} [Field F]
    (ζ : F) (hζ37 : ζ ^ 37 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 37 → ζ ^ k ≠ 1) :
    (∀ P Q R : E37, e37 ζ (P + Q) R = e37 ζ P R * e37 ζ Q R ∧
                    e37 ζ P (Q + R) = e37 ζ P Q * e37 ζ P R) ∧
    (∀ P Q : E37, e37 ζ P P = 1 ∧ e37 ζ Q P = (e37 ζ P Q)⁻¹) ∧
    (∀ P : E37, (∀ Q : E37, e37 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E37, e37 ζ (phi37 P) Q = e37 ζ P (phi37Bar Q) ∧ e37 ζ (phi37 P) (phi37 Q) = e37 ζ P Q) ∧
    (∀ P Q : E37, psi37a P = (0, 0) → psi37a Q = (0, 0) → e37 ζ P Q = 1) ∧
    (∀ P Q : E37, psi37b P = (0, 0) → psi37b Q = (0, 0) → e37 ζ P Q = 1) ∧
    (∀ P Q : E37, psi37a P = (0, 0) → P ≠ (0, 0) → psi37b Q = (0, 0) → Q ≠ (0, 0) → e37 ζ P Q ≠ 1) ∧
    (∀ P : E37, e37 ζ P (phi37 P) = 1 ↔ psi37a P = (0, 0) ∨ psi37b P = (0, 0)) := by
  have hpow0 : ∀ z : ZMod 37, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R
    constructor
    · unfold e37
      have hs : symp37 (P + Q) R = symp37 P R + symp37 Q R := by
        unfold symp37; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod37 ζ hζ37]
    · unfold e37
      have hs : symp37 P (Q + R) = symp37 P Q + symp37 P R := by
        unfold symp37; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod37 ζ hζ37]
  · intro P Q
    constructor
    · unfold e37 symp37
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e37
      have hs : symp37 Q P = -symp37 P Q := by unfold symp37; ring
      rw [hs, ζ_pow_neg_zmod37 ζ hζ37]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e37, symp37] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e37, symp37] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e37 symp37 phi37 phi37Bar; congr 2; ring
    · unfold e37 symp37 phi37; congr 2; ring
  · intro P Q hP hQ
    unfold e37 symp37
    rw [(e37_ker_a_iff P).mp hP, (e37_ker_a_iff Q).mp hQ]
    have : P.1 * (27 * Q.1) - 27 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hP hQ
    unfold e37 symp37
    rw [(e37_ker_b_iff P).mp hP, (e37_ker_b_iff Q).mp hQ]
    have : P.1 * (11 * Q.1) - 11 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hPa hP0 hQb hQ0 he1
    have hP2 := (e37_ker_a_iff P).mp hPa
    have hQ2 := (e37_ker_b_iff Q).mp hQb
    have ha : P.1 ≠ 0 := fun h0 => hP0 (Prod.ext h0 (by rw [hP2, h0]; ring))
    have hc : Q.1 ≠ 0 := fun h0 => hQ0 (Prod.ext h0 (by rw [hQ2, h0]; ring))
    have h0 : symp37 P Q = 0 := hpow0 _ he1
    unfold symp37 at h0; rw [hP2, hQ2] at h0
    have hs : P.1 * (11 * Q.1) - 27 * P.1 * Q.1 = (-16 : ZMod 37) * (P.1 * Q.1) := by ring
    rw [hs] at h0
    rcases zmod37_mul_eq_zero _ _ h0 with h16 | hac
    · exact absurd h16 (by decide)
    · rcases zmod37_mul_eq_zero _ _ hac with h1 | h2
      · exact ha h1
      · exact hc h2
  · intro P
    have h37 : (37 : ZMod 37) = 0 := rfl
    have hfac : symp37 P (phi37 P) = (P.2 - 27 * P.1) * (P.2 - 11 * P.1) := by
      unfold symp37 phi37
      calc P.1 * (P.1 - P.2) - P.2 * -P.2
          = (P.2 - 27 * P.1) * (P.2 - 11 * P.1) + (37 : ZMod 37) * (P.1 * P.2 - 8 * P.1 ^ 2) := by ring
        _ = (P.2 - 27 * P.1) * (P.2 - 11 * P.1) := by rw [h37, zero_mul, add_zero]
    constructor
    · intro he1
      have h0 : symp37 P (phi37 P) = 0 := hpow0 _ he1
      rw [hfac] at h0
      rcases zmod37_mul_eq_zero _ _ h0 with ha | hb
      · left; exact (e37_ker_a_iff P).mpr (sub_eq_zero.mp ha)
      · right; exact (e37_ker_b_iff P).mpr (sub_eq_zero.mp hb)
    · intro hor
      unfold e37; rw [hfac]
      rcases hor with ha | hb
      · rw [(e37_ker_a_iff P).mp ha]
        have : (27 * P.1 - 27 * P.1) * (27 * P.1 - 11 * P.1) = 0 := by ring
        rw [this]; simp
      · rw [(e37_ker_b_iff P).mp hb]
        have : (11 * P.1 - 27 * P.1) * (11 * P.1 - 11 * P.1) = 0 := by ring
        rw [this]; simp

end B48D_2
