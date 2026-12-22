import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B50D_2

abbrev E61 := ZMod 61 × ZMod 61

def phi61 (P : E61) : E61 := (-P.2, P.1 - P.2)
def phi61Bar (P : E61) : E61 := (P.2 - P.1, -P.1)
def psi61a (P : E61) : E61 := (9 * P.1 - 4 * P.2, 4 * P.1 + 5 * P.2)
def psi61b (P : E61) : E61 := (5 * P.1 + 4 * P.2, -4 * P.1 + 9 * P.2)
def symp61 (P Q : E61) : ZMod 61 := P.1 * Q.2 - P.2 * Q.1

def e61 {F : Type*} [Field F] (ζ : F) (P Q : E61) : F :=
  ζ ^ (symp61 P Q).val

private theorem ζ_pow_add_zmod61 {F : Type*} [Field F] (ζ : F) (hζ61 : ζ ^ 61 = 1) (x y : ZMod 61) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 61 * ((x.val + y.val) / 61) + (x.val + y.val) % 61 = x.val + y.val := Nat.div_add_mod _ 61
  calc ζ ^ ((x.val + y.val) % 61)
      = ζ ^ ((x.val + y.val) % 61) * (ζ ^ 61) ^ ((x.val + y.val) / 61) := by rw [hζ61, one_pow, mul_one]
    _ = ζ ^ (61 * ((x.val + y.val) / 61) + (x.val + y.val) % 61) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod61 {F : Type*} [Field F] (ζ : F) (hζ61 : ζ ^ 61 = 1) (x : ZMod 61) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod61 ζ hζ61, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod61_coprime : ∀ x : ZMod 61, x ≠ 0 → Nat.Coprime x.val 61 := by decide

private theorem zmod61_inv_exists (x : ZMod 61) (hx : x ≠ 0) : ∃ y : ZMod 61, y * x = 1 := by
  have hc := zmod61_coprime x hx
  refine ⟨((Nat.gcdA x.val 61 : ℤ) : ZMod 61), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 61
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 61)) hg
  push_cast at hcast
  have h61 : (61 : ZMod 61) = 0 := rfl
  rw [h61, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod61_mul_eq_zero (u v : ZMod 61) (h : u * v = 0) : u = 0 ∨ v = 0 := by
  by_cases hu : u = 0
  · exact Or.inl hu
  · right
    rcases zmod61_inv_exists u hu with ⟨y, hy⟩
    calc v = (y * u) * v := by rw [hy, one_mul]
      _ = y * (u * v) := by ring
      _ = 0 := by rw [h, mul_zero]

private theorem e61_ker_a_iff (P : E61) : psi61a P = (0, 0) ↔ P.2 = 48 * P.1 := by
  have h61 : (61 : ZMod 61) = 0 := rfl
  constructor
  · intro h
    have h1 : 9 * P.1 - 4 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 48 * P.1 - 46 * (9 * P.1 - 4 * P.2) + (61 : ZMod 61) * (6 * P.1 - 3 * P.2) := by ring
      _ = 48 * P.1 - 46 * 0 + 0 * (6 * P.1 - 3 * P.2) := by rw [h1, h61]
      _ = 48 * P.1 := by ring
  · intro h
    unfold psi61a; apply Prod.ext
    · dsimp only; rw [h]
      calc 9 * P.1 - 4 * (48 * P.1) = -((61 : ZMod 61) * (3 * P.1)) := by ring
        _ = 0 := by rw [h61, zero_mul, neg_zero]
    · dsimp only; rw [h]
      calc 4 * P.1 + 5 * (48 * P.1) = (61 : ZMod 61) * (4 * P.1) := by ring
        _ = 0 := by rw [h61, zero_mul]

private theorem e61_ker_b_iff (P : E61) : psi61b P = (0, 0) ↔ P.2 = 14 * P.1 := by
  have h61 : (61 : ZMod 61) = 0 := rfl
  constructor
  · intro h
    have h1 : 5 * P.1 + 4 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 14 * P.1 + 46 * (5 * P.1 + 4 * P.2) - (61 : ZMod 61) * (4 * P.1 + 3 * P.2) := by ring
      _ = 14 * P.1 + 46 * 0 - 0 * (4 * P.1 + 3 * P.2) := by rw [h1, h61]
      _ = 14 * P.1 := by ring
  · intro h
    unfold psi61b; apply Prod.ext
    · dsimp only; rw [h]
      calc 5 * P.1 + 4 * (14 * P.1) = (61 : ZMod 61) * P.1 := by ring
        _ = 0 := by rw [h61, zero_mul]
    · dsimp only; rw [h]
      calc -4 * P.1 + 9 * (14 * P.1) = (61 : ZMod 61) * (2 * P.1) := by ring
        _ = 0 := by rw [h61, zero_mul]

/-- `j = 0` Split-Prime `E[61]` Symplectic Weil Pairing `e_{61}`, CM Eigenspace Lagrangian Isotropy &
    Exact Self-Pairing Vanishing Dichotomy `e_{61}(P, φ P) = 1 ↔ P ∈ ker([9 + 4ω]) ∪ ker([5 - 4ω])`. -/
theorem j0_e61_weil_pairing_self_pairing_dichotomy {F : Type*} [Field F]
    (ζ : F) (hζ61 : ζ ^ 61 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 61 → ζ ^ k ≠ 1) :
    (∀ P Q R : E61, e61 ζ (P + Q) R = e61 ζ P R * e61 ζ Q R ∧
                    e61 ζ P (Q + R) = e61 ζ P Q * e61 ζ P R) ∧
    (∀ P Q : E61, e61 ζ P P = 1 ∧ e61 ζ Q P = (e61 ζ P Q)⁻¹) ∧
    (∀ P : E61, (∀ Q : E61, e61 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E61, e61 ζ (phi61 P) Q = e61 ζ P (phi61Bar Q) ∧ e61 ζ (phi61 P) (phi61 Q) = e61 ζ P Q) ∧
    (∀ P Q : E61, psi61a P = (0, 0) → psi61a Q = (0, 0) → e61 ζ P Q = 1) ∧
    (∀ P Q : E61, psi61b P = (0, 0) → psi61b Q = (0, 0) → e61 ζ P Q = 1) ∧
    (∀ P Q : E61, psi61a P = (0, 0) → P ≠ (0, 0) → psi61b Q = (0, 0) → Q ≠ (0, 0) → e61 ζ P Q ≠ 1) ∧
    (∀ P : E61, e61 ζ P (phi61 P) = 1 ↔ psi61a P = (0, 0) ∨ psi61b P = (0, 0)) := by
  have hpow0 : ∀ z : ZMod 61, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R
    constructor
    · unfold e61
      have hs : symp61 (P + Q) R = symp61 P R + symp61 Q R := by
        unfold symp61; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod61 ζ hζ61]
    · unfold e61
      have hs : symp61 P (Q + R) = symp61 P Q + symp61 P R := by
        unfold symp61; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod61 ζ hζ61]
  · intro P Q
    constructor
    · unfold e61 symp61
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e61
      have hs : symp61 Q P = -symp61 P Q := by unfold symp61; ring
      rw [hs, ζ_pow_neg_zmod61 ζ hζ61]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e61, symp61] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e61, symp61] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e61 symp61 phi61 phi61Bar; congr 2; ring
    · unfold e61 symp61 phi61; congr 2; ring
  · intro P Q hP hQ
    unfold e61 symp61
    rw [(e61_ker_a_iff P).mp hP, (e61_ker_a_iff Q).mp hQ]
    have : P.1 * (48 * Q.1) - 48 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hP hQ
    unfold e61 symp61
    rw [(e61_ker_b_iff P).mp hP, (e61_ker_b_iff Q).mp hQ]
    have : P.1 * (14 * Q.1) - 14 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hPa hP0 hQb hQ0 he1
    have hP2 := (e61_ker_a_iff P).mp hPa
    have hQ2 := (e61_ker_b_iff Q).mp hQb
    have ha : P.1 ≠ 0 := fun h0 => hP0 (Prod.ext h0 (by rw [hP2, h0]; ring))
    have hc : Q.1 ≠ 0 := fun h0 => hQ0 (Prod.ext h0 (by rw [hQ2, h0]; ring))
    have h0 : symp61 P Q = 0 := hpow0 _ he1
    unfold symp61 at h0; rw [hP2, hQ2] at h0
    have hs : P.1 * (14 * Q.1) - 48 * P.1 * Q.1 = (-34 : ZMod 61) * (P.1 * Q.1) := by ring
    rw [hs] at h0
    rcases zmod61_mul_eq_zero _ _ h0 with h34 | hac
    · exact absurd h34 (by decide)
    · rcases zmod61_mul_eq_zero _ _ hac with h1 | h2
      · exact ha h1
      · exact hc h2
  · intro P
    have h61 : (61 : ZMod 61) = 0 := rfl
    have hfac : symp61 P (phi61 P) = (P.2 - 48 * P.1) * (P.2 - 14 * P.1) := by
      unfold symp61 phi61
      calc P.1 * (P.1 - P.2) - P.2 * -P.2
          = (P.2 - 48 * P.1) * (P.2 - 14 * P.1) + (61 : ZMod 61) * (P.1 * P.2 - 11 * P.1 ^ 2) := by ring
        _ = (P.2 - 48 * P.1) * (P.2 - 14 * P.1) := by rw [h61, zero_mul, add_zero]
    constructor
    · intro he1
      have h0 : symp61 P (phi61 P) = 0 := hpow0 _ he1
      rw [hfac] at h0
      rcases zmod61_mul_eq_zero _ _ h0 with ha | hb
      · left; exact (e61_ker_a_iff P).mpr (sub_eq_zero.mp ha)
      · right; exact (e61_ker_b_iff P).mpr (sub_eq_zero.mp hb)
    · intro hor
      unfold e61; rw [hfac]
      rcases hor with ha | hb
      · rw [(e61_ker_a_iff P).mp ha]
        have : (48 * P.1 - 48 * P.1) * (48 * P.1 - 14 * P.1) = 0 := by ring
        rw [this]; simp
      · rw [(e61_ker_b_iff P).mp hb]
        have : (14 * P.1 - 48 * P.1) * (14 * P.1 - 14 * P.1) = 0 := by ring
        rw [this]; simp

end B50D_2
