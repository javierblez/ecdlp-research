import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B54D_1

abbrev E71 := ZMod 71 × ZMod 71

def phi71 (P : E71) : E71 := (-P.2, P.1 - P.2)
def phi71Bar (P : E71) : E71 := (P.2 - P.1, -P.1)
def symp71 (P Q : E71) : ZMod 71 := P.1 * Q.2 - P.2 * Q.1

def e71 {F : Type*} [Field F] (ζ : F) (P Q : E71) : F :=
  ζ ^ (symp71 P Q).val

private theorem ζ_pow_add_zmod71 {F : Type*} [Field F] (ζ : F) (hζ71 : ζ ^ 71 = 1) (x y : ZMod 71) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hq : 71 * ((x.val + y.val) / 71) + (x.val + y.val) % 71 = x.val + y.val := Nat.div_add_mod _ 71
  calc ζ ^ ((x.val + y.val) % 71)
      = ζ ^ ((x.val + y.val) % 71) * (ζ ^ 71) ^ ((x.val + y.val) / 71) := by rw [hζ71, one_pow, mul_one]
    _ = ζ ^ (71 * ((x.val + y.val) / 71) + (x.val + y.val) % 71) := by rw [← pow_mul, ← pow_add, add_comm]
    _ = ζ ^ (x.val + y.val) := by rw [hq]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem ζ_pow_neg_zmod71 {F : Type*} [Field F] (ζ : F) (hζ71 : ζ ^ 71 = 1) (x : ZMod 71) :
    ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
  have h : ζ ^ (-x).val * ζ ^ x.val = 1 := by
    rw [← ζ_pow_add_zmod71 ζ hζ71, neg_add_cancel]; simp
  exact eq_inv_of_mul_eq_one_left h

private theorem zmod71_char_ne_zero : ∀ c : ZMod 71, c ^ 2 + c + 1 ≠ 0 := by decide
private theorem zmod71_coprime : ∀ x : ZMod 71, x ≠ 0 → Nat.Coprime x.val 71 := by decide

private theorem zmod71_inv_exists (x : ZMod 71) (hx : x ≠ 0) : ∃ y : ZMod 71, y * x = 1 := by
  have hc := zmod71_coprime x hx
  refine ⟨((Nat.gcdA x.val 71 : ℤ) : ZMod 71), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 71
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 71)) hg
  push_cast at hcast
  have h71 : (71 : ZMod 71) = 0 := rfl
  rw [h71, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod71_norm_eq_zero (a b : ZMod 71) (h : a ^ 2 - a * b + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    have ha2 : a * a = 0 := by simpa [sq] using h
    by_cases ha : a = 0
    · exact ⟨ha, rfl⟩
    · rcases zmod71_inv_exists a ha with ⟨y, hy⟩
      have : a = 0 := by calc a = (y * a) * a := by rw [hy, one_mul]
        _ = y * (a * a) := by ring
        _ = 0 := by rw [ha2, mul_zero]
      exact absurd this ha
  · exfalso
    rcases zmod71_inv_exists b hb with ⟨y, hy⟩
    apply zmod71_char_ne_zero (-a * y)
    calc (-a * y) ^ 2 + (-a * y) + 1
        = (a ^ 2 - a * b + b ^ 2) * y ^ 2 + (1 - y * b) * (1 + y * b - a * y) := by ring
      _ = 0 * y ^ 2 + (1 - 1) * (1 + 1 - a * y) := by rw [h, hy]
      _ = 0 := by ring

/-- `j = 0` Inert-Prime `E[71]` Symplectic Weil Pairing `e_{71}` & Universal Verheul Distortion
    Non-Degeneracy `∀ P ≠ 0, e_{71}(P, φ P) ≠ 1` over ANY `Field F`. -/
theorem j0_e71_weil_pairing_verheul_distortion {F : Type*} [Field F]
    (ζ : F) (hζ71 : ζ ^ 71 = 1) (hprim : ∀ k : ℕ, 0 < k → k < 71 → ζ ^ k ≠ 1) :
    (∀ P Q R : E71, e71 ζ (P + Q) R = e71 ζ P R * e71 ζ Q R ∧
                    e71 ζ P (Q + R) = e71 ζ P Q * e71 ζ P R) ∧
    (∀ P Q : E71, e71 ζ P P = 1 ∧ e71 ζ Q P = (e71 ζ P Q)⁻¹) ∧
    (∀ P : E71, (∀ Q : E71, e71 ζ P Q = 1) → P = (0, 0)) ∧
    (∀ P Q : E71, e71 ζ (phi71 P) Q = e71 ζ P (phi71Bar Q) ∧ e71 ζ (phi71 P) (phi71 Q) = e71 ζ P Q) ∧
    (∀ P : E71, symp71 P (phi71 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2) ∧
    (∀ P : E71, P ≠ (0, 0) → e71 ζ P (phi71 P) ≠ 1) := by
  have hpow0 : ∀ z : ZMod 71, ζ ^ z.val = 1 → z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero z).mp h0))
    exact hprim z.val hpos z.val_lt hz
  have hself : ∀ P : E71, symp71 P (phi71 P) = P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2 := fun P => by
    unfold symp71 phi71; ring
  refine ⟨?_, ?_, ?_, ?_, hself, ?_⟩
  · intro P Q R
    constructor
    · unfold e71
      have hs : symp71 (P + Q) R = symp71 P R + symp71 Q R := by
        unfold symp71; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod71 ζ hζ71]
    · unfold e71
      have hs : symp71 P (Q + R) = symp71 P Q + symp71 P R := by
        unfold symp71; simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hs, ζ_pow_add_zmod71 ζ hζ71]
  · intro P Q
    constructor
    · unfold e71 symp71
      have hs : P.1 * P.2 - P.2 * P.1 = 0 := by ring
      rw [hs]; simp
    · unfold e71
      have hs : symp71 Q P = -symp71 P Q := by unfold symp71; ring
      rw [hs, ζ_pow_neg_zmod71 ζ hζ71]
  · intro P hall
    have h1 : ζ ^ P.1.val = 1 := by simpa [e71, symp71] using hall (0, 1)
    have h2 : ζ ^ (-P.2).val = 1 := by simpa [e71, symp71] using hall (1, 0)
    exact Prod.ext (hpow0 P.1 h1) (neg_eq_zero.mp (hpow0 (-P.2) h2))
  · intro P Q
    constructor
    · unfold e71 symp71 phi71 phi71Bar; congr 2; ring
    · unfold e71 symp71 phi71; congr 2; ring
  · intro P hP he1
    have h0 : symp71 P (phi71 P) = 0 := hpow0 _ he1
    rw [hself P] at h0
    rcases zmod71_norm_eq_zero P.1 P.2 h0 with ⟨h1, h2⟩
    exact hP (Prod.ext h1 h2)

end B54D_1
