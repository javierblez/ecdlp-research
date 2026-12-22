import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B41E_1

def phiD7 {F : Type*} [Field F] (s x y : F) : F × F :=
  let x0 := (7 + s) / 2
  let t := (-7 + 21 * s) / 2
  let α := (1 - s) / 2
  let d := x - x0
  ((x + t / d) / α ^ 2, y * (1 - t / d ^ 2) / α ^ 3)

/-- Classical Class-Number-1 CM Curve `D = -7` (`j = -3375 = -15^3`, `y^2 = x^3 - 35*x + 98`)
    Explicit Twist-Free Degree-2 CM Self-Endomorphism `[(1 - √-7)/2]` Theorem over ANY `Field F`. -/
theorem cm_d7_explicit_deg2_self_endomorphism {F : Type*} [Field F]
    (s : F) (h2 : (2 : F) ≠ 0) (h7 : (7 : F) ≠ 0) (hs : s ^ 2 = -7) :
    let a : F := -35
    let b : F := 98
    let x0 : F := (7 + s) / 2
    let t : F := (-7 + 21 * s) / 2
    let α : F := (1 - s) / 2
    (1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2) = -3375) ∧
    (x0 ^ 3 + a * x0 + b = 0 ∧ 3 * x0 ^ 2 + a = t) ∧
    (a - 5 * t = α ^ 4 * a ∧ b - 7 * x0 * t = α ^ 6 * b) ∧
    (∀ x y : F, y ^ 2 = x ^ 3 + a * x + b → x ≠ x0 →
      let (ex, ey) := phiD7 s x y
      ey ^ 2 = ex ^ 3 + a * ex + b) := by
  dsimp only
  have hs3 : s ^ 3 = -7 * s := by rw [show s ^ 3 = s ^ 2 * s by ring, hs]
  have hs4 : s ^ 4 = 49 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]; ring
  have hs5 : s ^ 5 = 49 * s := by rw [show s ^ 5 = s ^ 4 * s by ring, hs4]
  have hs6 : s ^ 6 = -343 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs]; ring
  have hα4 : ((1 - s) / 2) ^ 4 = (1 + 3 * s) / 2 := by
    field_simp [h2]; ring_nf; simp only [hs, hs3, hs4]; ring
  have hα6 : ((1 - s) / 2) ^ 6 = (9 - 5 * s) / 2 := by
    field_simp [h2]; ring_nf; simp only [hs, hs3, hs4, hs5, hs6]; ring
  have hα : (1 - s) / 2 ≠ 0 := by
    intro h0
    have h1 : 1 - s = 0 := (div_eq_zero_iff.mp h0).resolve_right h2
    have hmul : (1 - s) * (1 + s) = 8 := by
      calc (1 - s) * (1 + s) = 1 - s ^ 2 := by ring
        _ = 8 := by rw [hs]; ring
    rw [h1, zero_mul] at hmul
    have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
    exact h8 hmul.symm
  have hΔ : 4 * (-35 : F) ^ 3 + 27 * (98 : F) ^ 2 ≠ 0 := by
    have hfac : 4 * (-35 : F) ^ 3 + 27 * (98 : F) ^ 2 = 2 ^ 8 * 7 ^ 3 := by ring
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 8 h2) (pow_ne_zero 3 h7)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_eq_iff hΔ]; ring
  · constructor
    · field_simp [h2]; ring_nf; simp only [hs, hs3]; ring
    · field_simp [h2]; ring_nf; simp only [hs]; ring
  · constructor
    · rw [hα4]; field_simp [h2]; ring
    · rw [hα6]; field_simp [h2]; ring_nf; simp only [hs]; ring
  · intro x y hon hne
    unfold phiD7; dsimp only
    set d := x - (7 + s) / 2
    set α := (1 - s) / 2
    have hd : d ≠ 0 := sub_ne_zero.mpr hne
    have hαne : α ≠ 0 := hα
    have hα4' : α ^ 4 = (1 + 3 * s) / 2 := hα4
    have hα6' : α ^ 6 = (9 - 5 * s) / 2 := hα6
    field_simp [hαne, hd]
    rw [hα4', hα6']
    dsimp only [d]
    field_simp [h2]
    ring_nf
    simp only [hon, hs, hs3, hs4, hs5]
    ring

theorem cm_d7_abstract_glv_ring_law {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hchar : ∀ Q : G, φ (φ Q) - φ Q + (2 : ℤ) • Q = 0) :
    ∀ Q : G, φ (φ Q) - φ Q = (-2 : ℤ) • Q ∧
      φ (φ (φ Q)) = (-1 : ℤ) • φ Q - (2 : ℤ) • Q := by
  intro Q
  have h1 : φ (φ Q) - φ Q = (-2 : ℤ) • Q := by
    have h := congrArg (fun x => x - (2 : ℤ) • Q) (hchar Q)
    calc φ (φ Q) - φ Q = φ (φ Q) - φ Q + (2 : ℤ) • Q - (2 : ℤ) • Q := by abel
      _ = 0 - (2 : ℤ) • Q := h
      _ = (-2 : ℤ) • Q := by rw [neg_zsmul]; abel
  refine ⟨h1, ?_⟩
  have h2 := hchar (φ Q)
  have h3 := hchar Q
  calc φ (φ (φ Q)) = (φ (φ (φ Q)) - φ (φ Q) + (2 : ℤ) • φ Q) + (φ (φ Q) - φ Q + (2 : ℤ) • Q)
        - (1 : ℤ) • φ Q - (2 : ℤ) • Q := by rw [one_zsmul, two_zsmul]; abel
    _ = 0 + 0 - (1 : ℤ) • φ Q - (2 : ℤ) • Q := by rw [h2, h3]
    _ = (-1 : ℤ) • φ Q - (2 : ℤ) • Q := by rw [neg_zsmul, one_zsmul]; abel

end B41E_1
