import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B54D_2

abbrev E97 := ZMod 97 × ZMod 97

def phi97 (P : E97) : E97 := (-P.2, P.1 - P.2)
def phi97Bar (P : E97) : E97 := (P.2 - P.1, -P.1)
def psi97a (P : E97) : E97 := (11 * P.1 - 3 * P.2, 3 * P.1 + 8 * P.2)
def psi97b (P : E97) : E97 := (8 * P.1 + 3 * P.2, -3 * P.1 + 11 * P.2)
def symp97 (P Q : E97) : ZMod 97 := P.1 * Q.2 - P.2 * Q.1

def e97 {F : Type*} [Field F] (ζ : F) (P Q : E97) : F :=
  ζ ^ (symp97 P Q).val

private theorem ζ_pow_add_zmod97 {F : Type*} [Field F] (ζ : F) (hζ97 : ζ ^ 97 = 1) (x y : ZMod 97) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 97 * ((x.val + y.val) / 97) + (x.val + y.val) % 97 = x.val + y.val := Nat.div_add_mod _ 97
  calc ζ ^ ((x.val + y.val) % 97)
      = ζ ^ ((x.val + y.val) % 97) * (ζ ^ 97) ^ ((x.val + y.val) / 97) := by rw [hζ97, one_pow, mul_one]
    _ = ζ ^ (97 * ((x.val + y.val) / 97) + (x.val + y.val) % 97) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod97 {F : Type*} [Field F] (ζ : F) (hζ97 : ζ ^ 97 = 1) (x : ZMod 97) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod97 ζ hζ97, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod97_coprime : ∀ x : ZMod 97, x ≠ 0 → Nat.Coprime x.val 97 := by decide

private theorem zmod97_inv_exists (x : ZMod 97) (hx : x ≠ 0) : ∃ y : ZMod 97, y * x = 1 := by
  have hc := zmod97_coprime x hx
  refine ⟨((Nat.gcdA x.val 97 : ℤ) : ZMod 97), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 97
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 97)) hg
  push_cast at hcast
  have h97 : (97 : ZMod 97) = 0 := rfl
  rw [h97, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod97_mul_eq_zero (u v : ZMod 97) (h : u * v = 0) : u = 0 ∨ v = 0 := by
  by_cases hu : u = 0
  · exact Or.inl hu
  · right
    rcases zmod97_inv_exists u hu with ⟨y, hy⟩
    calc v = (y * u) * v := by rw [hy, one_mul]
      _ = y * (u * v) := by ring
      _ = 0 := by rw [h, mul_zero]

private theorem e97_ker_a_iff (P : E97) : psi97a P = (0, 0) ↔ P.2 = 36 * P.1 := by
  have h97 : (97 : ZMod 97) = 0 := rfl
  constructor
  · intro h
    have h1 : 11 * P.1 - 3 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 36 * P.1 - 65 * (11 * P.1 - 3 * P.2) + (97 : ZMod 97) * (7 * P.1 - 2 * P.2) := by ring
      _ = 36 * P.1 - 65 * 0 + 0 * (7 * P.1 - 2 * P.2) := by rw [h1, h97]
      _ = 36 * P.1 := by ring
  · intro h
    unfold psi97a; apply Prod.ext
    · dsimp only; rw [h]
      calc 11 * P.1 - 3 * (36 * P.1) = -((97 : ZMod 97) * P.1) := by ring
        _ = 0 := by rw [h97, zero_mul, neg_zero]
    · dsimp only; rw [h]
      calc 3 * P.1 + 8 * (36 * P.1) = (97 : ZMod 97) * (3 * P.1) := by ring
        _ = 0 := by rw [h97, zero_mul]

private theorem e97_ker_b_iff (P : E97) : psi97b P = (0, 0) ↔ P.2 = 62 * P.1 := by
  have h97 : (97 : ZMod 97) = 0 := rfl
  constructor
  · intro h
    have h1 : 8 * P.1 + 3 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 62 * P.1 + 65 * (8 * P.1 + 3 * P.2) - (97 : ZMod 97) * (6 * P.1 + 2 * P.2) := by ring
      _ = 62 * P.1 + 65 * 0 - 0 * (6 * P.1 + 2 * P.2) := by rw [h1, h97]
      _ = 62 * P.1 := by ring
  · intro h
    unfold psi97b; apply Prod.ext
    · dsimp only; rw [h]
      calc 8 * P.1 + 3 * (62 * P.1) = (97 : ZMod 97) * (2 * P.1) := by ring
        _ = 0 := by rw [h97, zero_mul]
    · dsimp only; rw [h]
      calc -3 * P.1 + 11 * (62 * P.1) = (97 : ZMod 97) * (7 * P.1) := by ring
        _ = 0 := by rw [h97, zero_mul]

/-- `j = 0` Split-Prime `E[97]` Symplectic Weil Pairing `e_{97}`, CM Eigenspace Lagrangian Isotropy &
    Exact Self-Pairing Vanishing Dichotomy `e_{97}(P, φ P) = 1 ↔ P ∈ ker([11 + 3ω]) ∪ ker([8 - 3ω])`. -/
theorem j0_e97_weil_pairing_self_pairing_dichotomy {F : Type*} [Field F]
    (ζ : F) (hζ97 : ζ ^ 97 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 97 → ζ ^ k ≠ 1) :
    (∀ P Q R : E97, e97 ζ (P + Q) R = e97 ζ P R * e97 ζ Q R ∧
                    e97 ζ P (Q + R) = e97 ζ P Q * e97 ζ P R) ∧
    (∀ P Q : E97, e97 ζ P P = 1 ∧ e97 ζ Q P = (e97 ζ P Q)⁻¹) ∧
    (∀ P : E97, (∀ Q : E97, e97 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E97, e97 ζ (phi97 P) Q = e97 ζ P (phi97Bar Q) ∧ e97 ζ (phi97 P) (phi97 Q) = e97 ζ P Q) ∧
    (∀ P Q : E97, psi97a P = (0, 0) → psi97a Q = (0, 0) → e97 ζ P Q = 1) ∧
    (∀ P Q : E97, psi97b P = (0, 0) → psi97b Q = (0, 0) → e97 ζ P Q = 1) ∧
    (∀ P Q : E97, psi97a P = (0, 0) → P ≠ (0, 0) → psi97b Q = (0, 0) → Q ≠ (0, 0) → e97 ζ P Q ≠ 1) ∧
    (∀ P : E97, e97 ζ P (phi97 P) = 1 ↔ psi97a P = (0, 0) ∨ psi97b P = (0, 0)) := by
  have hpow0 : ∀ z : ZMod 97, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R
    constructor
    · unfold e97
      have hs : symp97 (P + Q) R = symp97 P R + symp97 Q R := by
        unfold symp97; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod97 ζ hζ97]
    · unfold e97
      have hs : symp97 P (Q + R) = symp97 P Q + symp97 P R := by
        unfold symp97; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod97 ζ hζ97]
  · intro P Q
    constructor
    · unfold e97 symp97
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e97
      have hs : symp97 Q P = -symp97 P Q := by unfold symp97; ring
      rw [hs, ζ_pow_neg_zmod97 ζ hζ97]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e97, symp97] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e97, symp97] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e97 symp97 phi97 phi97Bar; congr 2; ring
    · unfold e97 symp97 phi97; congr 2; ring
  · intro P Q hP hQ
    unfold e97 symp97
    rw [(e97_ker_a_iff P).mp hP, (e97_ker_a_iff Q).mp hQ]
    have : P.1 * (36 * Q.1) - 36 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hP hQ
    unfold e97 symp97
    rw [(e97_ker_b_iff P).mp hP, (e97_ker_b_iff Q).mp hQ]
    have : P.1 * (62 * Q.1) - 62 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hPa hP0 hQb hQ0 he1
    have hP2 := (e97_ker_a_iff P).mp hPa
    have hQ2 := (e97_ker_b_iff Q).mp hQb
    have ha : P.1 ≠ 0 := fun h0 => hP0 (Prod.ext h0 (by rw [hP2, h0]; ring))
    have hc : Q.1 ≠ 0 := fun h0 => hQ0 (Prod.ext h0 (by rw [hQ2, h0]; ring))
    have h0 : symp97 P Q = 0 := hpow0 _ he1
    unfold symp97 at h0; rw [hP2, hQ2] at h0
    have hs : P.1 * (62 * Q.1) - 36 * P.1 * Q.1 = (26 : ZMod 97) * (P.1 * Q.1) := by ring
    rw [hs] at h0
    rcases zmod97_mul_eq_zero _ _ h0 with h26 | hac
    · exact absurd h26 (by decide)
    · rcases zmod97_mul_eq_zero _ _ hac with h1 | h2
      · exact ha h1
      · exact hc h2
  · intro P
    have h97 : (97 : ZMod 97) = 0 := rfl
    have hfac : symp97 P (phi97 P) = (P.2 - 36 * P.1) * (P.2 - 62 * P.1) := by
      unfold symp97 phi97
      calc P.1 * (P.1 - P.2) - P.2 * -P.2
          = (P.2 - 36 * P.1) * (P.2 - 62 * P.1) + (97 : ZMod 97) * (P.1 * P.2 - 23 * P.1 ^ 2) := by ring
        _ = (P.2 - 36 * P.1) * (P.2 - 62 * P.1) := by rw [h97, zero_mul, add_zero]
    constructor
    · intro he1
      have h0 : symp97 P (phi97 P) = 0 := hpow0 _ he1
      rw [hfac] at h0
      rcases zmod97_mul_eq_zero _ _ h0 with ha | hb
      · left; exact (e97_ker_a_iff P).mpr (sub_eq_zero.mp ha)
      · right; exact (e97_ker_b_iff P).mpr (sub_eq_zero.mp hb)
    · intro hor
      unfold e97; rw [hfac]
      rcases hor with ha | hb
      · rw [(e97_ker_a_iff P).mp ha]
        have : (36 * P.1 - 36 * P.1) * (36 * P.1 - 62 * P.1) = 0 := by ring
        rw [this]; simp
      · rw [(e97_ker_b_iff P).mp hb]
        have : (62 * P.1 - 36 * P.1) * (62 * P.1 - 62 * P.1) = 0 := by ring
        rw [this]; simp

end B54D_2
