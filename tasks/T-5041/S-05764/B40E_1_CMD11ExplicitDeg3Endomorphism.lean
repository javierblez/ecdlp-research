import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B40E_1

def phiD11 {F : Type*} [Field F] (s x y : F) : F × F :=
  let x0 := 11 + s
  let t := 132 + 132 * s
  let u := -968 + 352 * s
  let α := (1 - s) / 2
  let d := x - x0
  ((x + t / d + u / d ^ 2) / α ^ 2, y * (1 - t / d ^ 2 - 2 * u / d ^ 3) / α ^ 3)

/-- Classical Class-Number-1 CM Curve `D = -11` (`j = -32768 = -32^3`, `y^2 = x^3 - 264*x + 1694`)
    Explicit Degree-3 CM Endomorphism `[(1 - √-11)/2]` Theorem over ANY `Field F`. -/
theorem cm_d11_explicit_deg3_endomorphism {F : Type*} [Field F]
    (s : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h11 : (11 : F) ≠ 0) (hs : s ^ 2 = -11) :
    let a : F := -264
    let b : F := 1694
    let x0 : F := 11 + s
    let t : F := 132 + 132 * s
    let u : F := -968 + 352 * s
    let α : F := (1 - s) / 2
    (1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2) = -32768) ∧
    (3 * x0 ^ 4 + 6 * a * x0 ^ 2 + 12 * b * x0 - a ^ 2 = 0) ∧
    (a - 5 * t = α ^ 4 * a ∧ b - 7 * (u + x0 * t) = α ^ 6 * b) ∧
    (∀ x y : F, y ^ 2 = x ^ 3 + a * x + b → x ≠ x0 →
      let (ex, ey) := phiD11 s x y
      ey ^ 2 = ex ^ 3 + a * ex + b) := by
  dsimp only
  have hs3 : s ^ 3 = -11 * s := by rw [show s ^ 3 = s ^ 2 * s by ring, hs]
  have hs4 : s ^ 4 = 121 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]; ring
  have hs5 : s ^ 5 = 121 * s := by rw [show s ^ 5 = s ^ 4 * s by ring, hs4]
  have hs6 : s ^ 6 = -1331 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs]; ring
  have hs7 : s ^ 7 = -1331 * s := by rw [show s ^ 7 = s ^ 6 * s by ring, hs6]
  have hs8 : s ^ 8 = 14641 := by rw [show s ^ 8 = (s ^ 2) ^ 4 by ring, hs]; ring
  have hα4 : ((1 - s) / 2) ^ 4 = (7 + 5 * s) / 2 := by
    field_simp [h2]; ring_nf; simp only [hs, hs3, hs4]; ring
  have hα6 : ((1 - s) / 2) ^ 6 = 5 - 8 * s := by
    field_simp [h2]; ring_nf; simp only [hs, hs3, hs4, hs5, hs6]; ring
  have hα : (1 - s) / 2 ≠ 0 := by
    intro h0
    have h1 : 1 - s = 0 := (div_eq_zero_iff.mp h0).resolve_right h2
    have hmul : (1 - s) * (1 + s) = 12 := by
      calc (1 - s) * (1 + s) = 1 - s ^ 2 := by ring
        _ = 12 := by rw [hs]; ring
    rw [h1, zero_mul] at hmul
    have h12 : (12 : F) ≠ 0 := by
      rw [show (12 : F) = 2 ^ 2 * 3 by ring]; exact mul_ne_zero (pow_ne_zero 2 h2) h3
    exact h12 hmul.symm
  have hΔ : 4 * (-264 : F) ^ 3 + 27 * (1694 : F) ^ 2 ≠ 0 := by
    have hfac : 4 * (-264 : F) ^ 3 + 27 * (1694 : F) ^ 2 = 2 ^ 2 * 3 ^ 3 * 11 ^ 3 * 27 := by ring
    rw [hfac]
    have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 3 h3)) (pow_ne_zero 3 h11)) h27
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_eq_iff hΔ]; ring
  · ring_nf; simp only [hs, hs3, hs4]; ring
  · constructor
    · rw [hα4]; field_simp [h2]; ring
    · rw [hα6]; ring_nf; simp only [hs]; ring
  · intro x y hon hne
    unfold phiD11; dsimp only
    set d := x - (11 + s)
    set α := (1 - s) / 2
    have hd : d ≠ 0 := sub_ne_zero.mpr hne
    have hαne : α ≠ 0 := hα
    have hα4' : α ^ 4 = (7 + 5 * s) / 2 := hα4
    have hα6' : α ^ 6 = 5 - 8 * s := hα6
    field_simp [hαne, hd]
    rw [hα4', hα6']
    dsimp only [d]
    field_simp [h2]
    ring_nf
    simp only [hon, hs, hs3, hs4, hs5, hs6, hs7]
    ring

theorem cm_d11_abstract_glv_ring_law {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hchar : ∀ Q : G, φ (φ Q) - φ Q + (3 : ℤ) • Q = 0) :
    ∀ Q : G, φ (φ Q) - φ Q = (-3 : ℤ) • Q ∧ (φ (φ Q) - Q) + ((3 : ℤ) • Q - φ Q) = -Q := by
  intro Q
  have h1 : φ (φ Q) - φ Q = (-3 : ℤ) • Q := by
    have h := congrArg (fun x => x - (3 : ℤ) • Q) (hchar Q)
    calc φ (φ Q) - φ Q = φ (φ Q) - φ Q + (3 : ℤ) • Q - (3 : ℤ) • Q := by abel
      _ = 0 - (3 : ℤ) • Q := h
      _ = (-3 : ℤ) • Q := by rw [neg_zsmul]; abel
  refine ⟨h1, ?_⟩
  calc (φ (φ Q) - Q) + ((3 : ℤ) • Q - φ Q)
      = (φ (φ Q) - φ Q + (3 : ℤ) • Q) - Q := by abel
    _ = 0 - Q := by rw [hchar Q]
    _ = -Q := zero_sub Q

end B40E_1
