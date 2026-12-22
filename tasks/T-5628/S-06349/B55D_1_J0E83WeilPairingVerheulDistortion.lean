import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B55D_1

abbrev E83 := ZMod 83 × ZMod 83

def phi83 (P : E83) : E83 := (-P.2, P.1 - P.2)
def phi83Bar (P : E83) : E83 := (P.2 - P.1, -P.1)
def symp83 (P Q : E83) : ZMod 83 := P.1 * Q.2 - P.2 * Q.1

def e83 {F : Type*} [Field F] (ζ : F) (P Q : E83) : F :=
  ζ ^ (symp83 P Q).val

private theorem ζ_pow_add_zmod83 {F : Type*} [Field F] (ζ : F) (hζ83 : ζ ^ 83 = 1) (x y : ZMod 83) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 83 * ((x.val + y.val) / 83) + (x.val + y.val) % 83 = x.val + y.val := Nat.div_add_mod _ 83
  calc ζ ^ ((x.val + y.val) % 83)
      = ζ ^ ((x.val + y.val) % 83) * (ζ ^ 83) ^ ((x.val + y.val) / 83) := by rw [hζ83, one_pow, mul_one]
    _ = ζ ^ (83 * ((x.val + y.val) / 83) + (x.val + y.val) % 83) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod83 {F : Type*} [Field F] (ζ : F) (hζ83 : ζ ^ 83 = 1) (x : ZMod 83) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod83 ζ hζ83, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod83_char_ne_zero : ∀ c : ZMod 83, c ^ 2 + c + 1 ≠ 0 := by decide
private theorem zmod83_coprime : ∀ x : ZMod 83, x ≠ 0 → Nat.Coprime x.val 83 := by decide

private theorem zmod83_inv_exists (x : ZMod 83) (hx : x ≠ 0) : ∃ y : ZMod 83, y * x = 1 := by
  have hc := zmod83_coprime x hx
  refine ⟨((Nat.gcdA x.val 83 : ℤ) : ZMod 83), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 83
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 83)) hg
  push_cast at hcast
  have h83 : (83 : ZMod 83) = 0 := rfl
  rw [h83, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod83_norm_eq_zero (a b : ZMod 83) (h : a ^ 2 - a * b + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    have ha2 : a * a = 0 := by simpa [sq] using h
    by_cases ha : a = 0
    · exact ⟨ha, rfl⟩
    · rcases zmod83_inv_exists a ha with ⟨y, hy⟩
      have : a = 0 := by calc a = (y * a) * a := by rw [hy, one_mul]
        _ = y * (a * a) := by ring
        _ = 0 := by rw [ha2, mul_zero]
      exact absurd this ha
  · exfalso
    rcases zmod83_inv_exists b hb with ⟨y, hy⟩
    apply zmod83_char_ne_zero (-a * y)
    calc (-a * y) ^ 2 + (-a * y) + 1
        = (a ^ 2 - a * b + b ^ 2) * y ^ 2 + (1 - y * b) * (1 + y * b - a * y) := by ring
      _ = 0 * y ^ 2 + (1 - 1) * (1 + 1 - a * y) := by rw [h, hy]
      _ = 0 := by ring

/-- `j = 0` Inert-Prime `E[83]` Symplectic Weil Pairing `e_{83}` & Universal Verheul Distortion
    Non-Degeneracy `∀ P ≠ 0, e_{83}(P, φ P) ≠ 1` over ANY `Field F`. -/
theorem j0_e83_weil_pairing_verheul_distortion {F : Type*} [Field F]
    (ζ : F) (hζ83 : ζ ^ 83 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 83 → ζ ^ k ≠ 1) :
    (∀ P Q R : E83, e83 ζ (P + Q) R = e83 ζ P R * e83 ζ Q R ∧
                    e83 ζ P (Q + R) = e83 ζ P Q * e83 ζ P R) ∧
    (∀ P Q : E83, e83 ζ P P = 1 ∧ e83 ζ Q P = (e83 ζ P Q)⁻¹) ∧
    (∀ P : E83, (∀ Q : E83, e83 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E83, e83 ζ (phi83 P) Q = e83 ζ P (phi83Bar Q) ∧ e83 ζ (phi83 P) (phi83 Q) = e83 ζ P Q) ∧
    (∀ P : E83, symp83 P (phi83 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2) ∧
    (∀ P : E83, P ≠ (0, 0) → e83 ζ P (phi83 P) ≠ 1) := by
  have hpow0 : ∀ z : ZMod 83, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  have hself : ∀ P : E83, symp83 P (phi83 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2 := fun P => by
    unfold symp83 phi83; ring
  refine ⟨?_, ?_, ?_, ?_, hself, ?_⟩
  · intro P Q R
    constructor
    · unfold e83
      have hs : symp83 (P + Q) R = symp83 P R + symp83 Q R := by
        unfold symp83; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod83 ζ hζ83]
    · unfold e83
      have hs : symp83 P (Q + R) = symp83 P Q + symp83 P R := by
        unfold symp83; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod83 ζ hζ83]
  · intro P Q
    constructor
    · unfold e83 symp83
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e83
      have hs : symp83 Q P = -symp83 P Q := by unfold symp83; ring
      rw [hs, ζ_pow_neg_zmod83 ζ hζ83]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e83, symp83] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e83, symp83] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e83 symp83 phi83 phi83Bar; congr 2; ring
    · unfold e83 symp83 phi83; congr 2; ring
  · intro P hP he1
    have h0 : symp83 P (phi83 P) = 0 := hpow0 _ he1
    rw [hself P] at h0
    rcases zmod83_norm_eq_zero P.1 P.2 h0 with ⟨h1, h2⟩
    exact hP (Prod.ext h1 h2)

end B55D_1
