import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B52D_2

abbrev E73 := ZMod 73 × ZMod 73

def phi73 (P : E73) : E73 := (-P.2, P.1 - P.2)
def phi73Bar (P : E73) : E73 := (P.2 - P.1, -P.1)
def psi73a (P : E73) : E73 := (9 * P.1 - P.2, P.1 + 8 * P.2)
def psi73b (P : E73) : E73 := (8 * P.1 + P.2, -P.1 + 9 * P.2)
def symp73 (P Q : E73) : ZMod 73 := P.1 * Q.2 - P.2 * Q.1

def e73 {F : Type*} [Field F] (ζ : F) (P Q : E73) : F :=
  ζ ^ (symp73 P Q).val

private theorem ζ_pow_add_zmod73 {F : Type*} [Field F] (ζ : F) (hζ73 : ζ ^ 73 = 1) (x y : ZMod 73) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 73 * ((x.val + y.val) / 73) + (x.val + y.val) % 73 = x.val + y.val := Nat.div_add_mod _ 73
  calc ζ ^ ((x.val + y.val) % 73)
      = ζ ^ ((x.val + y.val) % 73) * (ζ ^ 73) ^ ((x.val + y.val) / 73) := by rw [hζ73, one_pow, mul_one]
    _ = ζ ^ (73 * ((x.val + y.val) / 73) + (x.val + y.val) % 73) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod73 {F : Type*} [Field F] (ζ : F) (hζ73 : ζ ^ 73 = 1) (x : ZMod 73) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod73 ζ hζ73, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod73_coprime : ∀ x : ZMod 73, x ≠ 0 → Nat.Coprime x.val 73 := by decide

private theorem zmod73_inv_exists (x : ZMod 73) (hx : x ≠ 0) : ∃ y : ZMod 73, y * x = 1 := by
  have hc := zmod73_coprime x hx
  refine ⟨((Nat.gcdA x.val 73 : ℤ) : ZMod 73), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 73
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 73)) hg
  push_cast at hcast
  have h73 : (73 : ZMod 73) = 0 := rfl
  rw [h73, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod73_mul_eq_zero (u v : ZMod 73) (h : u * v = 0) : u = 0 ∨ v = 0 := by
  by_cases hu : u = 0
  · exact Or.inl hu
  · right
    rcases zmod73_inv_exists u hu with ⟨y, hy⟩
    calc v = (y * u) * v := by rw [hy, one_mul]
      _ = y * (u * v) := by ring
      _ = 0 := by rw [h, mul_zero]

private theorem e73_ker_a_iff (P : E73) : psi73a P = (0, 0) ↔ P.2 = 9 * P.1 := by
  have h73 : (73 : ZMod 73) = 0 := rfl
  constructor
  · intro h
    have h1 : 9 * P.1 - P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 9 * P.1 - (9 * P.1 - P.2) := by ring
      _ = 9 * P.1 - 0 := by rw [h1]
      _ = 9 * P.1 := by ring
  · intro h
    unfold psi73a; apply Prod.ext
    · dsimp only; rw [h]; ring
    · dsimp only; rw [h]
      calc P.1 + 8 * (9 * P.1) = (73 : ZMod 73) * P.1 := by ring
        _ = 0 := by rw [h73, zero_mul]

private theorem e73_ker_b_iff (P : E73) : psi73b P = (0, 0) ↔ P.2 = 65 * P.1 := by
  have h73 : (73 : ZMod 73) = 0 := rfl
  constructor
  · intro h
    have h1 : 8 * P.1 + P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 65 * P.1 + (8 * P.1 + P.2) - (73 : ZMod 73) * P.1 := by ring
      _ = 65 * P.1 + 0 - 0 * P.1 := by rw [h1, h73]
      _ = 65 * P.1 := by ring
  · intro h
    unfold psi73b; apply Prod.ext
    · dsimp only; rw [h]
      calc 8 * P.1 + 65 * P.1 = (73 : ZMod 73) * P.1 := by ring
        _ = 0 := by rw [h73, zero_mul]
    · dsimp only; rw [h]
      calc -P.1 + 9 * (65 * P.1) = (73 : ZMod 73) * (8 * P.1) := by ring
        _ = 0 := by rw [h73, zero_mul]

/-- `j = 0` Split-Prime `E[73]` Symplectic Weil Pairing `e_{73}`, CM Eigenspace Lagrangian Isotropy &
    Exact Self-Pairing Vanishing Dichotomy `e_{73}(P, φ P) = 1 ↔ P ∈ ker([9 + ω]) ∪ ker([8 - ω])`. -/
theorem j0_e73_weil_pairing_self_pairing_dichotomy {F : Type*} [Field F]
    (ζ : F) (hζ73 : ζ ^ 73 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 73 → ζ ^ k ≠ 1) :
    (∀ P Q R : E73, e73 ζ (P + Q) R = e73 ζ P R * e73 ζ Q R ∧
                    e73 ζ P (Q + R) = e73 ζ P Q * e73 ζ P R) ∧
    (∀ P Q : E73, e73 ζ P P = 1 ∧ e73 ζ Q P = (e73 ζ P Q)⁻¹) ∧
    (∀ P : E73, (∀ Q : E73, e73 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E73, e73 ζ (phi73 P) Q = e73 ζ P (phi73Bar Q) ∧ e73 ζ (phi73 P) (phi73 Q) = e73 ζ P Q) ∧
    (∀ P Q : E73, psi73a P = (0, 0) → psi73a Q = (0, 0) → e73 ζ P Q = 1) ∧
    (∀ P Q : E73, psi73b P = (0, 0) → psi73b Q = (0, 0) → e73 ζ P Q = 1) ∧
    (∀ P Q : E73, psi73a P = (0, 0) → P ≠ (0, 0) → psi73b Q = (0, 0) → Q ≠ (0, 0) → e73 ζ P Q ≠ 1) ∧
    (∀ P : E73, e73 ζ P (phi73 P) = 1 ↔ psi73a P = (0, 0) ∨ psi73b P = (0, 0)) := by
  have hpow0 : ∀ z : ZMod 73, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R
    constructor
    · unfold e73
      have hs : symp73 (P + Q) R = symp73 P R + symp73 Q R := by
        unfold symp73; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod73 ζ hζ73]
    · unfold e73
      have hs : symp73 P (Q + R) = symp73 P Q + symp73 P R := by
        unfold symp73; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod73 ζ hζ73]
  · intro P Q
    constructor
    · unfold e73 symp73
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e73
      have hs : symp73 Q P = -symp73 P Q := by unfold symp73; ring
      rw [hs, ζ_pow_neg_zmod73 ζ hζ73]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e73, symp73] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e73, symp73] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e73 symp73 phi73 phi73Bar; congr 2; ring
    · unfold e73 symp73 phi73; congr 2; ring
  · intro P Q hP hQ
    unfold e73 symp73
    rw [(e73_ker_a_iff P).mp hP, (e73_ker_a_iff Q).mp hQ]
    have : P.1 * (9 * Q.1) - 9 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hP hQ
    unfold e73 symp73
    rw [(e73_ker_b_iff P).mp hP, (e73_ker_b_iff Q).mp hQ]
    have : P.1 * (65 * Q.1) - 65 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hPa hP0 hQb hQ0 he1
    have hP2 := (e73_ker_a_iff P).mp hPa
    have hQ2 := (e73_ker_b_iff Q).mp hQb
    have ha : P.1 ≠ 0 := fun h0 => hP0 (Prod.ext h0 (by rw [hP2, h0]; ring))
    have hc : Q.1 ≠ 0 := fun h0 => hQ0 (Prod.ext h0 (by rw [hQ2, h0]; ring))
    have h0 : symp73 P Q = 0 := hpow0 _ he1
    unfold symp73 at h0; rw [hP2, hQ2] at h0
    have hs : P.1 * (65 * Q.1) - 9 * P.1 * Q.1 = (56 : ZMod 73) * (P.1 * Q.1) := by ring
    rw [hs] at h0
    rcases zmod73_mul_eq_zero _ _ h0 with h56 | hac
    · exact absurd h56 (by decide)
    · rcases zmod73_mul_eq_zero _ _ hac with h1 | h2
      · exact ha h1
      · exact hc h2
  · intro P
    have h73 : (73 : ZMod 73) = 0 := rfl
    have hfac : symp73 P (phi73 P) = (P.2 - 9 * P.1) * (P.2 - 65 * P.1) := by
      unfold symp73 phi73
      calc P.1 * (P.1 - P.2) - P.2 * -P.2
          = (P.2 - 9 * P.1) * (P.2 - 65 * P.1) + (73 : ZMod 73) * (P.1 * P.2 - 8 * P.1 ^ 2) := by ring
        _ = (P.2 - 9 * P.1) * (P.2 - 65 * P.1) := by rw [h73, zero_mul, add_zero]
    constructor
    · intro he1
      have h0 : symp73 P (phi73 P) = 0 := hpow0 _ he1
      rw [hfac] at h0
      rcases zmod73_mul_eq_zero _ _ h0 with ha | hb
      · left; exact (e73_ker_a_iff P).mpr (sub_eq_zero.mp ha)
      · right; exact (e73_ker_b_iff P).mpr (sub_eq_zero.mp hb)
    · intro hor
      unfold e73; rw [hfac]
      rcases hor with ha | hb
      · rw [(e73_ker_a_iff P).mp ha]
        have : (9 * P.1 - 9 * P.1) * (9 * P.1 - 65 * P.1) = 0 := by ring
        rw [this]; simp
      · rw [(e73_ker_b_iff P).mp hb]
        have : (65 * P.1 - 9 * P.1) * (65 * P.1 - 65 * P.1) = 0 := by ring
        rw [this]; simp

end B52D_2
