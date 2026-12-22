import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B55D_2

abbrev E103 := ZMod 103 × ZMod 103

def phi103 (P : E103) : E103 := (-P.2, P.1 - P.2)
def phi103Bar (P : E103) : E103 := (P.2 - P.1, -P.1)
def psi103a (P : E103) : E103 := (11 * P.1 - 2 * P.2, 2 * P.1 + 9 * P.2)
def psi103b (P : E103) : E103 := (9 * P.1 + 2 * P.2, -2 * P.1 + 11 * P.2)
def symp103 (P Q : E103) : ZMod 103 := P.1 * Q.2 - P.2 * Q.1

def e103 {F : Type*} [Field F] (ζ : F) (P Q : E103) : F :=
  ζ ^ (symp103 P Q).val

private theorem ζ_pow_add_zmod103 {F : Type*} [Field F] (ζ : F) (hζ103 : ζ ^ 103 = 1) (x y : ZMod 103) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 103 * ((x.val + y.val) / 103) + (x.val + y.val) % 103 = x.val + y.val := Nat.div_add_mod _ 103
  calc ζ ^ ((x.val + y.val) % 103)
      = ζ ^ ((x.val + y.val) % 103) * (ζ ^ 103) ^ ((x.val + y.val) / 103) := by rw [hζ103, one_pow, mul_one]
    _ = ζ ^ (103 * ((x.val + y.val) / 103) + (x.val + y.val) % 103) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod103 {F : Type*} [Field F] (ζ : F) (hζ103 : ζ ^ 103 = 1) (x : ZMod 103) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod103 ζ hζ103, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod103_cop_lo : ∀ k : Fin 52, k.val ≠ 0 → Nat.Coprime k.val 103 := by decide
private theorem zmod103_cop_hi : ∀ k : Fin 51, Nat.Coprime (k.val + 52) 103 := by decide

private theorem zmod103_coprime (x : ZMod 103) (hx : x ≠ 0) : Nat.Coprime x.val 103 := by
  have hx0 : x.val ≠ 0 := fun h0 => hx ((ZMod.val_eq_zero x).mp h0)
  by_cases hlt : x.val < 52
  · exact zmod103_cop_lo ⟨x.val, hlt⟩ hx0
  · have hge : 52 ≤ x.val := Nat.le_of_not_lt hlt
    have hsub : x.val - 52 < 51 := by have := x.val_lt; omega
    have heq : (x.val - 52) + 52 = x.val := Nat.sub_add_cancel hge
    simpa [heq] using zmod103_cop_hi ⟨x.val - 52, hsub⟩

private theorem zmod103_inv_exists (x : ZMod 103) (hx : x ≠ 0) : ∃ y : ZMod 103, y * x = 1 := by
  have hc := zmod103_coprime x hx
  refine ⟨((Nat.gcdA x.val 103 : ℤ) : ZMod 103), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 103
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 103)) hg
  push_cast at hcast
  have h103 : (103 : ZMod 103) = 0 := rfl
  rw [h103, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod103_mul_eq_zero (u v : ZMod 103) (h : u * v = 0) : u = 0 ∨ v = 0 := by
  by_cases hu : u = 0
  · exact Or.inl hu
  · right
    rcases zmod103_inv_exists u hu with ⟨y, hy⟩
    calc v = (y * u) * v := by rw [hy, one_mul]
      _ = y * (u * v) := by ring
      _ = 0 := by rw [h, mul_zero]

private theorem e103_ker_a_iff (P : E103) : psi103a P = (0, 0) ↔ P.2 = 57 * P.1 := by
  have h103 : (103 : ZMod 103) = 0 := rfl
  constructor
  · intro h
    have h1 : 11 * P.1 - 2 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 57 * P.1 - 52 * (11 * P.1 - 2 * P.2) + (103 : ZMod 103) * (5 * P.1 - P.2) := by ring
      _ = 57 * P.1 - 52 * 0 + 0 * (5 * P.1 - P.2) := by rw [h1, h103]
      _ = 57 * P.1 := by ring
  · intro h
    unfold psi103a; apply Prod.ext
    · dsimp only; rw [h]
      calc 11 * P.1 - 2 * (57 * P.1) = -((103 : ZMod 103) * P.1) := by ring
        _ = 0 := by rw [h103, zero_mul, neg_zero]
    · dsimp only; rw [h]
      calc 2 * P.1 + 9 * (57 * P.1) = (103 : ZMod 103) * (5 * P.1) := by ring
        _ = 0 := by rw [h103, zero_mul]

private theorem e103_ker_b_iff (P : E103) : psi103b P = (0, 0) ↔ P.2 = 47 * P.1 := by
  have h103 : (103 : ZMod 103) = 0 := rfl
  constructor
  · intro h
    have h1 : 9 * P.1 + 2 * P.2 = 0 := congrArg Prod.fst h
    calc P.2 = 47 * P.1 + 52 * (9 * P.1 + 2 * P.2) - (103 : ZMod 103) * (5 * P.1 + P.2) := by ring
      _ = 47 * P.1 + 52 * 0 - 0 * (5 * P.1 + P.2) := by rw [h1, h103]
      _ = 47 * P.1 := by ring
  · intro h
    unfold psi103b; apply Prod.ext
    · dsimp only; rw [h]
      calc 9 * P.1 + 2 * (47 * P.1) = (103 : ZMod 103) * P.1 := by ring
        _ = 0 := by rw [h103, zero_mul]
    · dsimp only; rw [h]
      calc -2 * P.1 + 11 * (47 * P.1) = (103 : ZMod 103) * (5 * P.1) := by ring
        _ = 0 := by rw [h103, zero_mul]

/-- `j = 0` Split-Prime `E[103]` Symplectic Weil Pairing `e_{103}`, CM Eigenspace Lagrangian Isotropy &
    Exact Self-Pairing Vanishing Dichotomy `e_{103}(P, φ P) = 1 ↔ P ∈ ker([11 + 2ω]) ∪ ker([9 - 2ω])`. -/
theorem j0_e103_weil_pairing_self_pairing_dichotomy {F : Type*} [Field F]
    (ζ : F) (hζ103 : ζ ^ 103 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 103 → ζ ^ k ≠ 1) :
    (∀ P Q R : E103, e103 ζ (P + Q) R = e103 ζ P R * e103 ζ Q R ∧
                     e103 ζ P (Q + R) = e103 ζ P Q * e103 ζ P R) ∧
    (∀ P Q : E103, e103 ζ P P = 1 ∧ e103 ζ Q P = (e103 ζ P Q)⁻¹) ∧
    (∀ P : E103, (∀ Q : E103, e103 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E103, e103 ζ (phi103 P) Q = e103 ζ P (phi103Bar Q) ∧ e103 ζ (phi103 P) (phi103 Q) = e103 ζ P Q) ∧
    (∀ P Q : E103, psi103a P = (0, 0) → psi103a Q = (0, 0) → e103 ζ P Q = 1) ∧
    (∀ P Q : E103, psi103b P = (0, 0) → psi103b Q = (0, 0) → e103 ζ P Q = 1) ∧
    (∀ P Q : E103, psi103a P = (0, 0) → P ≠ (0, 0) → psi103b Q = (0, 0) → Q ≠ (0, 0) → e103 ζ P Q ≠ 1) ∧
    (∀ P : E103, e103 ζ P (phi103 P) = 1 ↔ psi103a P = (0, 0) ∨ psi103b P = (0, 0)) := by
  have hpow0 : ∀ z : ZMod 103, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R
    constructor
    · unfold e103
      have hs : symp103 (P + Q) R = symp103 P R + symp103 Q R := by
        unfold symp103; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod103 ζ hζ103]
    · unfold e103
      have hs : symp103 P (Q + R) = symp103 P Q + symp103 P R := by
        unfold symp103; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod103 ζ hζ103]
  · intro P Q
    constructor
    · unfold e103 symp103
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e103
      have hs : symp103 Q P = -symp103 P Q := by unfold symp103; ring
      rw [hs, ζ_pow_neg_zmod103 ζ hζ103]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e103, symp103] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e103, symp103] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e103 symp103 phi103 phi103Bar; congr 2; ring
    · unfold e103 symp103 phi103; congr 2; ring
  · intro P Q hP hQ
    unfold e103 symp103
    rw [(e103_ker_a_iff P).mp hP, (e103_ker_a_iff Q).mp hQ]
    have : P.1 * (57 * Q.1) - 57 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hP hQ
    unfold e103 symp103
    rw [(e103_ker_b_iff P).mp hP, (e103_ker_b_iff Q).mp hQ]
    have : P.1 * (47 * Q.1) - 47 * P.1 * Q.1 = 0 := by ring
    rw [this]; simp
  · intro P Q hPa hP0 hQb hQ0 he1
    have hP2 := (e103_ker_a_iff P).mp hPa
    have hQ2 := (e103_ker_b_iff Q).mp hQb
    have ha : P.1 ≠ 0 := fun h0 => hP0 (Prod.ext h0 (by rw [hP2, h0]; ring))
    have hc : Q.1 ≠ 0 := fun h0 => hQ0 (Prod.ext h0 (by rw [hQ2, h0]; ring))
    have h0 : symp103 P Q = 0 := hpow0 _ he1
    unfold symp103 at h0; rw [hP2, hQ2] at h0
    have hs : P.1 * (47 * Q.1) - 57 * P.1 * Q.1 = (-10 : ZMod 103) * (P.1 * Q.1) := by ring
    rw [hs] at h0
    rcases zmod103_mul_eq_zero _ _ h0 with h10 | hac
    · exact absurd h10 (by decide)
    · rcases zmod103_mul_eq_zero _ _ hac with h1 | h2
      · exact ha h1
      · exact hc h2
  · intro P
    have h103 : (103 : ZMod 103) = 0 := rfl
    have hfac : symp103 P (phi103 P) = (P.2 - 57 * P.1) * (P.2 - 47 * P.1) := by
      unfold symp103 phi103
      calc P.1 * (P.1 - P.2) - P.2 * -P.2
          = (P.2 - 57 * P.1) * (P.2 - 47 * P.1) + (103 : ZMod 103) * (P.1 * P.2 - 26 * P.1 ^ 2) := by ring
        _ = (P.2 - 57 * P.1) * (P.2 - 47 * P.1) := by rw [h103, zero_mul, add_zero]
    constructor
    · intro he1
      have h0 : symp103 P (phi103 P) = 0 := hpow0 _ he1
      rw [hfac] at h0
      rcases zmod103_mul_eq_zero _ _ h0 with ha | hb
      · left; exact (e103_ker_a_iff P).mpr (sub_eq_zero.mp ha)
      · right; exact (e103_ker_b_iff P).mpr (sub_eq_zero.mp hb)
    · intro hor
      unfold e103; rw [hfac]
      rcases hor with ha | hb
      · rw [(e103_ker_a_iff P).mp ha]
        have : (57 * P.1 - 57 * P.1) * (57 * P.1 - 47 * P.1) = 0 := by ring
        rw [this]; simp
      · rw [(e103_ker_b_iff P).mp hb]
        have : (47 * P.1 - 57 * P.1) * (47 * P.1 - 47 * P.1) = 0 := by ring
        rw [this]; simp

end B55D_2
