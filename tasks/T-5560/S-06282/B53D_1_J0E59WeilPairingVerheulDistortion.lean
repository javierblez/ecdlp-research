import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B53D_1

abbrev E59 := ZMod 59 × ZMod 59

def phi59 (P : E59) : E59 := (-P.2, P.1 - P.2)
def phi59Bar (P : E59) : E59 := (P.2 - P.1, -P.1)
def symp59 (P Q : E59) : ZMod 59 := P.1 * Q.2 - P.2 * Q.1

def e59 {F : Type*} [Field F] (ζ : F) (P Q : E59) : F :=
  ζ ^ (symp59 P Q).val

private theorem ζ_pow_add_zmod59 {F : Type*} [Field F] (ζ : F) (hζ59 : ζ ^ 59 = 1) (x y : ZMod 59) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 59 * ((x.val + y.val) / 59) + (x.val + y.val) % 59 = x.val + y.val := Nat.div_add_mod _ 59
  calc ζ ^ ((x.val + y.val) % 59)
      = ζ ^ ((x.val + y.val) % 59) * (ζ ^ 59) ^ ((x.val + y.val) / 59) := by rw [hζ59, one_pow, mul_one]
    _ = ζ ^ (59 * ((x.val + y.val) / 59) + (x.val + y.val) % 59) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod59 {F : Type*} [Field F] (ζ : F) (hζ59 : ζ ^ 59 = 1) (x : ZMod 59) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod59 ζ hζ59, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod59_char_ne_zero : ∀ c : ZMod 59, c ^ 2 + c + 1 ≠ 0 := by decide
private theorem zmod59_coprime : ∀ x : ZMod 59, x ≠ 0 → Nat.Coprime x.val 59 := by decide

private theorem zmod59_inv_exists (x : ZMod 59) (hx : x ≠ 0) : ∃ y : ZMod 59, y * x = 1 := by
  have hc := zmod59_coprime x hx
  refine ⟨((Nat.gcdA x.val 59 : ℤ) : ZMod 59), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 59
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 59)) hg
  push_cast at hcast
  have h59 : (59 : ZMod 59) = 0 := rfl
  rw [h59, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod59_norm_eq_zero (a b : ZMod 59) (h : a ^ 2 - a * b + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    have ha2 : a * a = 0 := by simpa [sq] using h
    by_cases ha : a = 0
    · exact ⟨ha, rfl⟩
    · rcases zmod59_inv_exists a ha with ⟨y, hy⟩
      have : a = 0 := by calc a = (y * a) * a := by rw [hy, one_mul]
        _ = y * (a * a) := by ring
        _ = 0 := by rw [ha2, mul_zero]
      exact absurd this ha
  · exfalso
    rcases zmod59_inv_exists b hb with ⟨y, hy⟩
    apply zmod59_char_ne_zero (-a * y)
    calc (-a * y) ^ 2 + (-a * y) + 1
        = (a ^ 2 - a * b + b ^ 2) * y ^ 2 + (1 - y * b) * (1 + y * b - a * y) := by ring
      _ = 0 * y ^ 2 + (1 - 1) * (1 + 1 - a * y) := by rw [h, hy]
      _ = 0 := by ring

/-- `j = 0` Inert-Prime `E[59]` Symplectic Weil Pairing `e_{59}` & Universal Verheul Distortion
    Non-Degeneracy `∀ P ≠ 0, e_{59}(P, φ P) ≠ 1` over ANY `Field F`. -/
theorem j0_e59_weil_pairing_verheul_distortion {F : Type*} [Field F]
    (ζ : F) (hζ59 : ζ ^ 59 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 59 → ζ ^ k ≠ 1) :
    (∀ P Q R : E59, e59 ζ (P + Q) R = e59 ζ P R * e59 ζ Q R ∧
                    e59 ζ P (Q + R) = e59 ζ P Q * e59 ζ P R) ∧
    (∀ P Q : E59, e59 ζ P P = 1 ∧ e59 ζ Q P = (e59 ζ P Q)⁻¹) ∧
    (∀ P : E59, (∀ Q : E59, e59 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E59, e59 ζ (phi59 P) Q = e59 ζ P (phi59Bar Q) ∧ e59 ζ (phi59 P) (phi59 Q) = e59 ζ P Q) ∧
    (∀ P : E59, symp59 P (phi59 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2) ∧
    (∀ P : E59, P ≠ (0, 0) → e59 ζ P (phi59 P) ≠ 1) := by
  have hpow0 : ∀ z : ZMod 59, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  have hself : ∀ P : E59, symp59 P (phi59 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2 := fun P => by
    unfold symp59 phi59; ring
  refine ⟨?_, ?_, ?_, ?_, hself, ?_⟩
  · intro P Q R
    constructor
    · unfold e59
      have hs : symp59 (P + Q) R = symp59 P R + symp59 Q R := by
        unfold symp59; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod59 ζ hζ59]
    · unfold e59
      have hs : symp59 P (Q + R) = symp59 P Q + symp59 P R := by
        unfold symp59; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod59 ζ hζ59]
  · intro P Q
    constructor
    · unfold e59 symp59
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e59
      have hs : symp59 Q P = -symp59 P Q := by unfold symp59; ring
      rw [hs, ζ_pow_neg_zmod59 ζ hζ59]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e59, symp59] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e59, symp59] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e59 symp59 phi59 phi59Bar; congr 2; ring
    · unfold e59 symp59 phi59; congr 2; ring
  · intro P hP he1
    have h0 : symp59 P (phi59 P) = 0 := hpow0 _ he1
    rw [hself P] at h0
    rcases zmod59_norm_eq_zero P.1 P.2 h0 with ⟨h1, h2⟩
    exact hP (Prod.ext h1 h2)

end B53D_1
