import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B51D_1

abbrev E47 := ZMod 47 × ZMod 47

def phi47 (P : E47) : E47 := (-P.2, P.1 - P.2)
def phi47Bar (P : E47) : E47 := (P.2 - P.1, -P.1)
def symp47 (P Q : E47) : ZMod 47 := P.1 * Q.2 - P.2 * Q.1

def e47 {F : Type*} [Field F] (ζ : F) (P Q : E47) : F :=
  ζ ^ (symp47 P Q).val

private theorem ζ_pow_add_zmod47 {F : Type*} [Field F] (ζ : F) (hζ47 : ζ ^ 47 = 1) (x y : ZMod 47) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 47 * ((x.val + y.val) / 47) + (x.val + y.val) % 47 = x.val + y.val := Nat.div_add_mod _ 47
  calc ζ ^ ((x.val + y.val) % 47)
      = ζ ^ ((x.val + y.val) % 47) * (ζ ^ 47) ^ ((x.val + y.val) / 47) := by rw [hζ47, one_pow, mul_one]
    _ = ζ ^ (47 * ((x.val + y.val) / 47) + (x.val + y.val) % 47) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod47 {F : Type*} [Field F] (ζ : F) (hζ47 : ζ ^ 47 = 1) (x : ZMod 47) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod47 ζ hζ47, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod47_char_ne_zero : ∀ c : ZMod 47, c ^ 2 + c + 1 ≠ 0 := by decide
private theorem zmod47_coprime : ∀ x : ZMod 47, x ≠ 0 → Nat.Coprime x.val 47 := by decide

private theorem zmod47_inv_exists (x : ZMod 47) (hx : x ≠ 0) : ∃ y : ZMod 47, y * x = 1 := by
  have hc := zmod47_coprime x hx
  refine ⟨((Nat.gcdA x.val 47 : ℤ) : ZMod 47), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 47
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 47)) hg
  push_cast at hcast
  have h47 : (47 : ZMod 47) = 0 := rfl
  rw [h47, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod47_norm_eq_zero (a b : ZMod 47) (h : a ^ 2 - a * b + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    have ha2 : a * a = 0 := by simpa [sq] using h
    by_cases ha : a = 0
    · exact ⟨ha, rfl⟩
    · rcases zmod47_inv_exists a ha with ⟨y, hy⟩
      have : a = 0 := by calc a = (y * a) * a := by rw [hy, one_mul]
        _ = y * (a * a) := by ring
        _ = 0 := by rw [ha2, mul_zero]
      exact absurd this ha
  · exfalso
    rcases zmod47_inv_exists b hb with ⟨y, hy⟩
    apply zmod47_char_ne_zero (-a * y)
    calc (-a * y) ^ 2 + (-a * y) + 1
        = (a ^ 2 - a * b + b ^ 2) * y ^ 2 + (1 - y * b) * (1 + y * b - a * y) := by ring
      _ = 0 * y ^ 2 + (1 - 1) * (1 + 1 - a * y) := by rw [h, hy]
      _ = 0 := by ring

/-- `j = 0` Inert-Prime `E[47]` Symplectic Weil Pairing `e_{47}` & Universal Verheul Distortion
    Non-Degeneracy `∀ P ≠ 0, e_{47}(P, φ P) ≠ 1` over ANY `Field F`. -/
theorem j0_e47_weil_pairing_verheul_distortion {F : Type*} [Field F]
    (ζ : F) (hζ47 : ζ ^ 47 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 47 → ζ ^ k ≠ 1) :
    (∀ P Q R : E47, e47 ζ (P + Q) R = e47 ζ P R * e47 ζ Q R ∧
                    e47 ζ P (Q + R) = e47 ζ P Q * e47 ζ P R) ∧
    (∀ P Q : E47, e47 ζ P P = 1 ∧ e47 ζ Q P = (e47 ζ P Q)⁻¹) ∧
    (∀ P : E47, (∀ Q : E47, e47 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E47, e47 ζ (phi47 P) Q = e47 ζ P (phi47Bar Q) ∧ e47 ζ (phi47 P) (phi47 Q) = e47 ζ P Q) ∧
    (∀ P : E47, symp47 P (phi47 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2) ∧
    (∀ P : E47, P ≠ (0, 0) → e47 ζ P (phi47 P) ≠ 1) := by
  have hpow0 : ∀ z : ZMod 47, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  have hself : ∀ P : E47, symp47 P (phi47 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2 := fun P => by
    unfold symp47 phi47; ring
  refine ⟨?_, ?_, ?_, ?_, hself, ?_⟩
  · intro P Q R
    constructor
    · unfold e47
      have hs : symp47 (P + Q) R = symp47 P R + symp47 Q R := by
        unfold symp47; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod47 ζ hζ47]
    · unfold e47
      have hs : symp47 P (Q + R) = symp47 P Q + symp47 P R := by
        unfold symp47; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod47 ζ hζ47]
  · intro P Q
    constructor
    · unfold e47 symp47
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e47
      have hs : symp47 Q P = -symp47 P Q := by unfold symp47; ring
      rw [hs, ζ_pow_neg_zmod47 ζ hζ47]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e47, symp47] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e47, symp47] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e47 symp47 phi47 phi47Bar; congr 2; ring
    · unfold e47 symp47 phi47; congr 2; ring
  · intro P hP he1
    have h0 : symp47 P (phi47 P) = 0 := hpow0 _ he1
    rw [hself P] at h0
    rcases zmod47_norm_eq_zero P.1 P.2 h0 with ⟨h1, h2⟩
    exact hP (Prod.ext h1 h2)

end B51D_1
