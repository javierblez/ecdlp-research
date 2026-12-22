import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B42E_1

def kerD19 {F : Type*} [Field F] (s x : F) : F :=
  x ^ 2 - (19 + s) * x + 38 * (11 + s) / 5

def phiD19 {F : Type*} [Field F] (s x y : F) : F × F :=
  let α := (1 - s) / 2
  let K := kerD19 s x
  let Nx := x ^ 5 - (38 + 2 * s) * x ^ 4 + (950 + 190 * s) * x ^ 3 -
      (11552 + 3648 * s) * x ^ 2 + (60648 + 25992 * s) * x - (109744 + 63536 * s)
  let Ny := x ^ 6 - (57 + 3 * s) * x ^ 5 + 836 * x ^ 4 + (-2888 + 912 * s) * x ^ 3 -
      (25992 + 8664 * s) * x ^ 2 + (219488 + 23104 * s) * x - 438976
  (Nx / (α ^ 2 * K ^ 2), y * Ny / (α ^ 3 * K ^ 3))

/-- Classical Class-Number-1 CM Curve `D = -19` (`j = -884736 = -96^3`, `y^2 = x^3 - 152*x + 722`)
    Explicit Twist-Free Degree-5 CM Self-Endomorphism `[(1 - √-19)/2]` Theorem over ANY `Field F`. -/
theorem cm_d19_explicit_deg5_self_endomorphism {F : Type*} [Field F]
    (s : F) (h2 : (2 : F) ≠ 0) (h5 : (5 : F) ≠ 0) (h19 : (19 : F) ≠ 0) (hs : s ^ 2 = -19) :
    let a : F := -152
    let b : F := 722
    (1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2) = -884736) ∧
    (∀ x y : F, y ^ 2 = x ^ 3 + a * x + b → kerD19 s x ≠ 0 →
      let (ex, ey) := phiD19 s x y
      ey ^ 2 = ex ^ 3 + a * ex + b) := by
  dsimp only
  have hs3 : s ^ 3 = -19 * s := by rw [show s ^ 3 = s ^ 2 * s by ring, hs]
  have hs4 : s ^ 4 = 361 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]; ring
  have hs5 : s ^ 5 = 361 * s := by rw [show s ^ 5 = s ^ 4 * s by ring, hs4]
  have hs6 : s ^ 6 = -6859 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs]; ring
  have hs7 : s ^ 7 = -6859 * s := by rw [show s ^ 7 = s ^ 6 * s by ring, hs6]
  have hα4 : ((1 - s) / 2) ^ 4 = (31 + 9 * s) / 2 := by
    field_simp [h2]; ring_nf; simp only [hs, hs3, hs4]; ring
  have hα6 : ((1 - s) / 2) ^ 6 = -27 - 28 * s := by
    field_simp [h2]; ring_nf; simp only [hs, hs3, hs4, hs5, hs6]; ring
  have hα : (1 - s) / 2 ≠ 0 := by
    intro h0
    have h1 : 1 - s = 0 := (div_eq_zero_iff.mp h0).resolve_right h2
    have hmul : (1 - s) * (1 + s) = 20 := by
      calc (1 - s) * (1 + s) = 1 - s ^ 2 := by ring
        _ = 20 := by rw [hs]; ring
    rw [h1, zero_mul] at hmul
    have h20 : (20 : F) ≠ 0 := by
      rw [show (20 : F) = 2 ^ 2 * 5 by ring]; exact mul_ne_zero (pow_ne_zero 2 h2) h5
    exact h20 hmul.symm
  have hΔ : 4 * (-152 : F) ^ 3 + 27 * (722 : F) ^ 2 ≠ 0 := by
    have hfac : 4 * (-152 : F) ^ 3 + 27 * (722 : F) ^ 2 = 2 ^ 2 * 19 ^ 3 := by ring
    rw [hfac]; exact mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 3 h19)
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff hΔ]; ring
  · intro x y hon hK
    unfold phiD19; dsimp only
    set α := (1 - s) / 2
    set K := kerD19 s x
    have hαne : α ≠ 0 := hα
    have hKne : K ≠ 0 := hK
    have hα4' : α ^ 4 = (31 + 9 * s) / 2 := hα4
    have hα6' : α ^ 6 = -27 - 28 * s := hα6
    field_simp [hαne, hKne]
    rw [hα4', hα6']
    dsimp only [K]; unfold kerD19
    field_simp [h2, h5]
    ring_nf
    simp only [hon, hs, hs3, hs4, hs5, hs6, hs7]
    ring

theorem cm_d19_abstract_glv_ring_law {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hchar : ∀ Q : G, φ (φ Q) - φ Q + (5 : ℤ) • Q = 0) :
    ∀ Q : G, φ (φ Q) - φ Q = (-5 : ℤ) • Q ∧
      φ (φ (φ Q)) = (-4 : ℤ) • φ Q - (5 : ℤ) • Q := by
  intro Q
  have h1 : φ (φ Q) - φ Q = (-5 : ℤ) • Q := by
    have h := congrArg (fun x => x - (5 : ℤ) • Q) (hchar Q)
    calc φ (φ Q) - φ Q = φ (φ Q) - φ Q + (5 : ℤ) • Q - (5 : ℤ) • Q := by abel
      _ = 0 - (5 : ℤ) • Q := h
      _ = (-5 : ℤ) • Q := by rw [neg_zsmul]; abel
  refine ⟨h1, ?_⟩
  have h2 := hchar (φ Q)
  have h3 := hchar Q
  have h54 : (5 : ℤ) • φ Q - φ Q = (4 : ℤ) • φ Q := by
    have : (5 : ℤ) • φ Q = (4 : ℤ) • φ Q + (1 : ℤ) • φ Q := by rw [← add_zsmul]; norm_num
    rw [this, one_zsmul]; abel
  calc φ (φ (φ Q)) = (φ (φ (φ Q)) - φ (φ Q) + (5 : ℤ) • φ Q) + (φ (φ Q) - φ Q + (5 : ℤ) • Q)
        - ((5 : ℤ) • φ Q - φ Q) - (5 : ℤ) • Q := by abel
    _ = 0 + 0 - (4 : ℤ) • φ Q - (5 : ℤ) • Q := by rw [h2, h3, h54]
    _ = (-4 : ℤ) • φ Q - (5 : ℤ) • Q := by rw [neg_zsmul]; abel

end B42E_1
