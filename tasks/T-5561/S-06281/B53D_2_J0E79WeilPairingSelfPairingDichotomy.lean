import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B53D_2

abbrev E79 := ZMod 79 × ZMod 79

def phi79 (P : E79) : E79 := (-P.2, P.1 - P.2)
def phi79Bar (P : E79) : E79 := (P.2 - P.1, -P.1)
def psi79a (P : E79) : E79 := (10 * P.1 - 3 * P.2, 3 * P.1 + 7 * P.2)
def psi79b (P : E79) : E79 := (7 * P.1 + 3 * P.2, -3 * P.1 + 10 * P.2)
def symp79 (P Q : E79) : ZMod 79 := P.1 * Q.2 - P.2 * Q.1

def e79 {F : Type*} [Field F] (ζ : F) (P Q : E79) : F :=
  ζ ^ (symp79 P Q).val

private theorem ζ_pow_add_zmod79 {F : Type*} [Field F] (ζ : F) (hζ79 : ζ ^ 79 = 1) (x y : ZMod 79) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 79 * ((x.val + y.val) / 79) + (x.val + y.val) % 79 = x.val + y.val := Nat.div_add_mod _ 79
  calc ζ ^ ((x.val + y.val) % 79)
      = ζ ^ ((x.val + y.val) % 79) * (ζ ^ 79) ^ ((x.val + y.val) / 79) := by rw [hζ79, one_pow, mul_one]
    _ = ζ ^ (79 * ((x.val + y.val) / 79) + (x.val + y.val) % 79) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod79 {F : Type*} [Field F] (ζ : F) (hζ79 : ζ ^ 79 = 1) (x : ZMod 79) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod79 ζ hζ79, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod79_coprime : ∀ x : ZMod 79, x ≠ 0 → Nat.Coprime x.val 79 := by decide

private theorem zmod79_inv_exists (x : ZMod 79) (hx : x ≠ 0) : ∃ y : ZMod 79, y * x = 1 := by
  have hc := zmod79_coprime x hx
  refine ⟨((Nat.gcdA x.val 79 : ℤ) : ZMod 79), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 79
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 79)) hg
  push_cast at hcast
  have h79 : (79 : ZMod 79) = 0 := rfl
  rw [h79, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod79_mul_eq_zero (u v : ZMod 79) (h : u * v = 0) : u = 0 ∨ v = 0 := by
  by_cases hu : u = 0
  · exact Or.inl hu
  · right
    rcases zmod79_inv_exists u hu with ⟨y, hy⟩
    calc v = (y * u) * v := by rw [hy, one_mul]
      _ = y * (u * v) := by ring
      _ = 0 := by rw [h, mul_zero]

private theorem e79_ker_a_iff (P : E79) : psi79a P = (0, 0) ↔ P.2 = 56 * P.1 := by
  have h79 : (79 : ZMod 79) = 0 := rfl
  constructor
  · intro h
    have h1 : 10 * P.1 - 3 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 56 * P.1 - 53 * (10 * P.1 - 3 * P.2) + (79 : ZMod 79) * (6 * P.1 - 2 * P.2) := by ring
      _ = 56 * P.1 - 53 * 0 + 0 * (6 * P.1 - 2 * P.2) := by rw [h1, h79]
      _ = 56 * P.1 := by ring
  · intro h
    unfold psi79a; apply Prod.ext
    · dsimp only; rw [h]
      calc 10 * P.1 - 3 * (56 * P.1) = -((79 : ZMod 79) * (2 * P.1)) := by ring
        _ = 0 := by rw [h79, zero_mul, neg_zero]
    · dsimp only; rw [h]
      calc 3 * P.1 + 7 * (56 * P.1) = (79 : ZMod 79) * (5 * P.1) := by ring
        _ = 0 := by rw [h79, zero_mul]

private theorem e79_ker_b_iff (P : E79) : psi79b P = (0, 0) ↔ P.2 = 24 * P.1 := by
  have h79 : (79 : ZMod 79) = 0 := rfl
  constructor
  · intro h
    have h1 : 7 * P.1 + 3 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 24 * P.1 + 53 * (7 * P.1 + 3 * P.2) - (79 : ZMod 79) * (5 * P.1 + 2 * P.2) := by ring
      _ = 24 * P.1 + 53 * 0 - 0 * (5 * P.1 + 2 * P.2) := by rw [h1, h79]
      _ = 24 * P.1 := by ring
  · intro h
    unfold psi79b; apply Prod.ext
    · dsimp only; rw [h]
      calc 7 * P.1 + 3 * (24 * P.1) = (79 : ZMod 79) * P.1 := by ring
        _ = 0 := by rw [h79, zero_mul]
    · dsimp only; rw [h]
      calc -3 * P.1 + 10 * (24 * P.1) = (79 : ZMod 79) * (3 * P.1) := by ring
        _ = 0 := by rw [h79, zero_mul]

/-- `j = 0` Split-Prime `E[79]` Symplectic Weil Pairing `e_{79}`, CM Eigenspace Lagrangian Isotropy &
    Exact Self-Pairing Vanishing Dichotomy `e_{79}(P, φ P) = 1 ↔ P ∈ ker([10 + 3ω]) ∪ ker([7 - 3ω])`. -/
theorem j0_e79_weil_pairing_self_pairing_dichotomy {F : Type*} [Field F]
    (ζ : F) (hζ79 : ζ ^ 79 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 79 → ζ ^ k ≠ 1) :
    (∀ P Q R : E79, e79 ζ (P + Q) R = e79 ζ P R * e79 ζ Q R ∧
                    e79 ζ P (Q + R) = e79 ζ P Q * e79 ζ P R) ∧
    (∀ P Q : E79, e79 ζ P P = 1 ∧ e79 ζ Q P = (e79 ζ P Q)⁻¹) ∧
    (∀ P : E79, (∀ Q : E79, e79 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E79, e79 ζ (phi79 P) Q = e79 ζ P (phi79Bar Q) ∧ e79 ζ (phi79 P) (phi79 Q) = e79 ζ P Q) ∧
    (∀ P Q : E79, psi79a P = (0, 0) → psi79a Q = (0, 0) → e79 ζ P Q = 1) ∧
    (∀ P Q : E79, psi79b P = (0, 0) → psi79b Q = (0, 0) → e79 ζ P Q = 1) ∧
    (∀ P Q : E79, psi79a P = (0, 0) → P ≠ (0, 0) → psi79b Q = (0, 0) → Q ≠ (0, 0) → e79 ζ P Q ≠ 1) ∧
    (∀ P : E79, e79 ζ P (phi79 P) = 1 ↔ psi79a P = (0, 0) ∨ psi79b P = (0, 0)) := by
  have hpow0 : ∀ z : ZMod 79, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R
    constructor
    · unfold e79
      have hs : symp79 (P + Q) R = symp79 P R + symp79 Q R := by
        unfold symp79; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod79 ζ hζ79]
    · unfold e79
      have hs : symp79 P (Q + R) = symp79 P Q + symp79 P R := by
        unfold symp79; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod79 ζ hζ79]
  · intro P Q
    constructor
    · unfold e79 symp79
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e79
      have hs : symp79 Q P = -symp79 P Q := by unfold symp79; ring
      rw [hs, ζ_pow_neg_zmod79 ζ hζ79]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e79, symp79] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e79, symp79] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e79 symp79 phi79 phi79Bar; congr 2; ring
    · unfold e79 symp79 phi79; congr 2; ring
  · intro P Q hP hQ
    unfold e79 symp79
    rw [(e79_ker_a_iff P).mp hP, (e79_ker_a_iff Q).mp hQ]
    have : P.1 * (56 * Q.1) - 56 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hP hQ
    unfold e79 symp79
    rw [(e79_ker_b_iff P).mp hP, (e79_ker_b_iff Q).mp hQ]
    have : P.1 * (24 * Q.1) - 24 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hPa hP0 hQb hQ0 he1
    have hP2 := (e79_ker_a_iff P).mp hPa
    have hQ2 := (e79_ker_b_iff Q).mp hQb
    have ha : P.1 ≠ 0 := fun h0 => hP0 (Prod.ext h0 (by rw [hP2, h0]; ring))
    have hc : Q.1 ≠ 0 := fun h0 => hQ0 (Prod.ext h0 (by rw [hQ2, h0]; ring))
    have h0 : symp79 P Q = 0 := hpow0 _ he1
    unfold symp79 at h0; rw [hP2, hQ2] at h0
    have hs : P.1 * (24 * Q.1) - 56 * P.1 * Q.1 = (-32 : ZMod 79) * (P.1 * Q.1) := by ring
    rw [hs] at h0
    rcases zmod79_mul_eq_zero _ _ h0 with h32 | hac
    · exact absurd h32 (by decide)
    · rcases zmod79_mul_eq_zero _ _ hac with h1 | h2
      · exact ha h1
      · exact hc h2
  · intro P
    have h79 : (79 : ZMod 79) = 0 := rfl
    have hfac : symp79 P (phi79 P) = (P.2 - 56 * P.1) * (P.2 - 24 * P.1) := by
      unfold symp79 phi79
      calc P.1 * (P.1 - P.2) - P.2 * -P.2
          = (P.2 - 56 * P.1) * (P.2 - 24 * P.1) + (79 : ZMod 79) * (P.1 * P.2 - 17 * P.1 ^ 2) := by ring
        _ = (P.2 - 56 * P.1) * (P.2 - 24 * P.1) := by rw [h79, zero_mul, add_zero]
    constructor
    · intro he1
      have h0 : symp79 P (phi79 P) = 0 := hpow0 _ he1
      rw [hfac] at h0
      rcases zmod79_mul_eq_zero _ _ h0 with ha | hb
      · left; exact (e79_ker_a_iff P).mpr (sub_eq_zero.mp ha)
      · right; exact (e79_ker_b_iff P).mpr (sub_eq_zero.mp hb)
    · intro hor
      unfold e79; rw [hfac]
      rcases hor with ha | hb
      · rw [(e79_ker_a_iff P).mp ha]
        have : (56 * P.1 - 56 * P.1) * (56 * P.1 - 24 * P.1) = 0 := by ring
        rw [this]; simp
      · rw [(e79_ker_b_iff P).mp hb]
        have : (24 * P.1 - 56 * P.1) * (24 * P.1 - 24 * P.1) = 0 := by ring
        rw [this]; simp

end B53D_2
