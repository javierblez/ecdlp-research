import Mathlib
import Mathlib.Data.ZMod.Basic

namespace ECDLP.R1009

def onCurve {p : ℕ} [Fact p.Prime] (b x y : ZMod p) : Prop := y ^ 2 = x ^ 3 + b

structure AffinePoint {p : ℕ} [Fact p.Prime] (b : ZMod p) where
  x : ZMod p
  y : ZMod p
  prop : onCurve b x y

def neg {p : ℕ} [Fact p.Prime] {b : ZMod p} (P : AffinePoint b) : AffinePoint b :=
  ⟨P.x, -P.y, by
    have h₁ : onCurve b P.x P.y := P.prop
    simp only [onCurve, pow_two] at h₁ ⊢
    rw [← sub_eq_zero]
    ring_nf at h₁ ⊢
    simp_all [sub_eq_add_neg]
    <;> abel⟩

def phi {p : ℕ} [Fact p.Prime] {b : ZMod p} (β : ZMod p) (hβ : β ^ 2 + β + 1 = 0) (P : AffinePoint b) : AffinePoint b :=
  ⟨β * P.x, P.y, by
    have h₁ : onCurve b P.x P.y := P.prop
    have h1 : (β : ZMod p) ^ 3 = 1 := by
      have h2 : (β : ZMod p) ^ 2 + β + 1 = 0 := hβ
      have h3 : (β : ZMod p) ^ 3 - 1 = (β - 1) * (β ^ 2 + β + 1) := by ring
      have h4 : (β : ZMod p) ^ 3 - 1 = 0 := by
        rw [h3]
        rw [h2]
        simp [sub_mul, mul_sub]
        <;> ring_nf at * <;> simp_all
        <;> aesop
      have h5 : (β : ZMod p) ^ 3 = 1 := by
        rw [← sub_eq_zero]
        linear_combination h4
      exact h5
    have h6 : (P.y : ZMod p) ^ 2 = (β * P.x : ZMod p) ^ 3 + b := by
      have h7 : (P.y : ZMod p) ^ 2 = (P.x : ZMod p) ^ 3 + b := by
        simpa [onCurve] using h₁
      have h8 : (P.x : ZMod p) ^ 3 + b = (β * P.x : ZMod p) ^ 3 + b := by
        have h9 : (β * P.x : ZMod p) ^ 3 = (β : ZMod p) ^ 3 * (P.x : ZMod p) ^ 3 := by ring_nf
        rw [h9]
        rw [h1]
        <;> ring_nf at * <;> simp_all [mul_assoc]
        <;> aesop
      rw [h7]
      <;> rw [h8]
    simpa [onCurve] using h6
  ⟩

lemma phi_pow_three {p : ℕ} [Fact p.Prime] {b : ZMod p} (β : ZMod p) (hβ : β ^ 2 + β + 1 = 0) (P : AffinePoint b) :
    phi β hβ (phi β hβ (phi β hβ P)) = P := by
  simp only [phi, AffinePoint.mk.injEq] at *
  <;>
  (try simp_all [pow_succ, mul_assoc, ZMod.nat_cast_self]) <;>
  (try
    {
      have h1 : (β : ZMod p) ^ 3 = 1 := by
        have h2 : (β : ZMod p) ^ 2 + β + 1 = 0 := hβ
        have h3 : (β : ZMod p) ^ 3 - 1 = (β - 1) * (β ^ 2 + β + 1) := by ring
        have h4 : (β : ZMod p) ^ 3 - 1 = 0 := by
          rw [h3]
          rw [h2]
          simp [sub_mul, mul_sub]
          <;> ring_nf at * <;> simp_all
          <;> aesop
        have h5 : (β : ZMod p) ^ 3 = 1 := by
          rw [← sub_eq_zero]
          linear_combination h4
        exact h5
      simp_all [h1, pow_succ, mul_assoc]
      <;> ring_nf at * <;> simp_all [mul_assoc]
      <;> aesop
    }) <;>
  (try aesop)

lemma square_forces_3_torsion {p : ℕ} [Fact p.Prime] {b : ZMod p} {y₀ : ZMod p} (hb_sq : b = y₀ ^ 2) :
    ∃ (P : AffinePoint b), P.x = 0 ∧ P.y = y₀ := by
  refine' ⟨⟨0, y₀, _⟩, by simp, by simp⟩
  simp only [onCurve, pow_two, pow_three] at *
  rw [hb_sq]
  <;> ring_nf
  <;> simp_all [add_assoc]
  <;> aesop

lemma cube_forces_2_torsion {p : ℕ} [Fact p.Prime] {b : ZMod p} {c : ZMod p} (hb_cb : b = c ^ 3) :
    ∃ (P : AffinePoint b), P.x = -c ∧ P.y = 0 := by
  refine' ⟨⟨-c, 0, _⟩, by simp [neg_neg], by simp⟩
  simp only [onCurve, pow_two, pow_three] at *
  rw [hb_cb]
  <;> ring_nf
  <;> simp_all [add_assoc, neg_mul, mul_neg]
  <;> aesop

lemma no_zero_x {p : ℕ} [Fact p.Prime] {b : ZMod p} (hb_not_sq : ∀ (y₀ : ZMod p), b ≠ y₀ ^ 2) {x y : ZMod p} (h : onCurve b x y) : x ≠ 0 := by
  intro hx
  have h₁ : y ^ 2 = (0 : ZMod p) ^ 3 + b := by
    rw [hx] at h
    exact h
  have h₂ : y ^ 2 = b := by
    simp at h₁ ⊢
    <;> simp_all
  have h₃ : b = y ^ 2 := by
    rw [eq_comm] at h₂
    exact h₂
  have h₄ : b = y ^ 2 := h₃
  have h₅ : b ≠ y ^ 2 := hb_not_sq y
  exact h₅ h₄

lemma no_zero_y {p : ℕ} [Fact p.Prime] {b : ZMod p} (hb_not_cb : ∀ (c : ZMod p), b ≠ c ^ 3) {x y : ZMod p} (h : onCurve b x y) : y ≠ 0 := by
  intro hy
  have h₁ : (0 : ZMod p) ^ 2 = x ^ 3 + b := by
    rw [hy] at h
    exact h
  have h₂ : (0 : ZMod p) = x ^ 3 + b := by
    simp at h₁ ⊢
    <;> simp_all
  have h₃ : x ^ 3 + b = 0 := by
    rw [← h₂]
    <;> simp
  have h₄ : x ^ 3 = -b := by
    rw [← sub_eq_zero]
    linear_combination h₃
  have h₅ : b = (-x) ^ 3 := by
    calc
      b = - (x ^ 3) := by
        rw [← sub_eq_zero]
        linear_combination h₃
      _ = (-x) ^ 3 := by
        simp [pow_three, neg_mul, mul_neg]
        <;> ring_nf
        <;> simp_all [ZMod.nat_cast_self]
        <;> aesop
  have h₆ : b ≠ (-x) ^ 3 := hb_not_cb (-x)
  exact h₆ h₅

theorem H1 {p : ℕ} [Fact p.Prime] {b : ZMod p} (hb_not_sq : ∀ (y₀ : ZMod p), b ≠ y₀ ^ 2) (hb_not_cb : ∀ (c : ZMod p), b ≠ c ^ 3) :
    (∀ (x y : ZMod p), onCurve b x y → x ≠ 0 ∧ y ≠ 0) := by
  intro x y h
  exact ⟨no_zero_x hb_not_sq h, no_zero_y hb_not_cb h⟩

end ECDLP.R1009