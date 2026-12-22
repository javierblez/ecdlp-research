import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B50D_1

abbrev E41 := ZMod 41 × ZMod 41

def phi41 (P : E41) : E41 := (-P.2, P.1 - P.2)
def phi41Bar (P : E41) : E41 := (P.2 - P.1, -P.1)
def symp41 (P Q : E41) : ZMod 41 := P.1 * Q.2 - P.2 * Q.1

def e41 {F : Type*} [Field F] (ζ : F) (P Q : E41) : F :=
  ζ ^ (symp41 P Q).val

private theorem ζ_pow_add_zmod41 {F : Type*} [Field F] (ζ : F) (hζ41 : ζ ^ 41 = 1) (x y : ZMod 41) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 41 * ((x.val + y.val) / 41) + (x.val + y.val) % 41 = x.val + y.val := Nat.div_add_mod _ 41
  calc ζ ^ ((x.val + y.val) % 41)
      = ζ ^ ((x.val + y.val) % 41) * (ζ ^ 41) ^ ((x.val + y.val) / 41) := by rw [hζ41, one_pow, mul_one]
    _ = ζ ^ (41 * ((x.val + y.val) / 41) + (x.val + y.val) % 41) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod41 {F : Type*} [Field F] (ζ : F) (hζ41 : ζ ^ 41 = 1) (x : ZMod 41) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod41 ζ hζ41, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod41_char_ne_zero : ∀ c : ZMod 41, c ^ 2 + c + 1 ≠ 0 := by decide
private theorem zmod41_coprime : ∀ x : ZMod 41, x ≠ 0 → Nat.Coprime x.val 41 := by decide

private theorem zmod41_inv_exists (x : ZMod 41) (hx : x ≠ 0) : ∃ y : ZMod 41, y * x = 1 := by
  have hc := zmod41_coprime x hx
  refine ⟨((Nat.gcdA x.val 41 : ℤ) : ZMod 41), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 41
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 41)) hg
  push_cast at hcast
  have h41 : (41 : ZMod 41) = 0 := rfl
  rw [h41, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod41_norm_eq_zero (a b : ZMod 41) (h : a ^ 2 - a * b + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    have ha2 : a * a = 0 := by simpa [sq] using h
    by_cases ha : a = 0
    · exact ⟨ha, rfl⟩
    · rcases zmod41_inv_exists a ha with ⟨y, hy⟩
      have : a = 0 := by calc a = (y * a) * a := by rw [hy, one_mul]
        _ = y * (a * a) := by ring
        _ = 0 := by rw [ha2, mul_zero]
      exact absurd this ha
  · exfalso
    rcases zmod41_inv_exists b hb with ⟨y, hy⟩
    apply zmod41_char_ne_zero (-a * y)
    calc (-a * y) ^ 2 + (-a * y) + 1
        = (a ^ 2 - a * b + b ^ 2) * y ^ 2 + (1 - y * b) * (1 + y * b - a * y) := by ring
      _ = 0 * y ^ 2 + (1 - 1) * (1 + 1 - a * y) := by rw [h, hy]
      _ = 0 := by ring

/-- `j = 0` Inert-Prime `E[41]` Symplectic Weil Pairing `e_{41}` & Universal Verheul Distortion
    Non-Degeneracy `∀ P ≠ 0, e_{41}(P, φ P) ≠ 1` over ANY `Field F`. -/
theorem j0_e41_weil_pairing_verheul_distortion {F : Type*} [Field F]
    (ζ : F) (hζ41 : ζ ^ 41 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 41 → ζ ^ k ≠ 1) :
    (∀ P Q R : E41, e41 ζ (P + Q) R = e41 ζ P R * e41 ζ Q R ∧
                    e41 ζ P (Q + R) = e41 ζ P Q * e41 ζ P R) ∧
    (∀ P Q : E41, e41 ζ P P = 1 ∧ e41 ζ Q P = (e41 ζ P Q)⁻¹) ∧
    (∀ P : E41, (∀ Q : E41, e41 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E41, e41 ζ (phi41 P) Q = e41 ζ P (phi41Bar Q) ∧ e41 ζ (phi41 P) (phi41 Q) = e41 ζ P Q) ∧
    (∀ P : E41, symp41 P (phi41 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2) ∧
    (∀ P : E41, P ≠ (0, 0) → e41 ζ P (phi41 P) ≠ 1) := by
  have hpow0 : ∀ z : ZMod 41, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  have hself : ∀ P : E41, symp41 P (phi41 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2 := fun P => by
    unfold symp41 phi41; ring
  refine ⟨?_, ?_, ?_, ?_, hself, ?_⟩
  · intro P Q R
    constructor
    · unfold e41
      have hs : symp41 (P + Q) R = symp41 P R + symp41 Q R := by
        unfold symp41; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod41 ζ hζ41]
    · unfold e41
      have hs : symp41 P (Q + R) = symp41 P Q + symp41 P R := by
        unfold symp41; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod41 ζ hζ41]
  · intro P Q
    constructor
    · unfold e41 symp41
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e41
      have hs : symp41 Q P = -symp41 P Q := by unfold symp41; ring
      rw [hs, ζ_pow_neg_zmod41 ζ hζ41]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e41, symp41] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e41, symp41] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e41 symp41 phi41 phi41Bar; congr 2; ring
    · unfold e41 symp41 phi41; congr 2; ring
  · intro P hP he1
    have h0 : symp41 P (phi41 P) = 0 := hpow0 _ he1
    rw [hself P] at h0
    rcases zmod41_norm_eq_zero P.1 P.2 h0 with ⟨h1, h2⟩
    exact hP (Prod.ext h1 h2)

end B50D_1
