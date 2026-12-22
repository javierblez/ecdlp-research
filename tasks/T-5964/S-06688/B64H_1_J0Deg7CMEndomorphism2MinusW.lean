import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B64H_1

def d2mw {F : Type*} [CommRing F] (ω b x : F) : F :=
  (2 - ω) * x ^ 3 - 4 * (1 + ω) * b

def nx2mw {F : Type*} [CommRing F] (ω b x : F) : F :=
  x * (x ^ 6 + (44 + 48 * ω) * b * x ^ 3 + (16 + 48 * ω) * b ^ 2)

def ny2mw {F : Type*} [CommRing F] (ω b x : F) : F :=
  x ^ 9 - (96 + 108 * ω) * b * x ^ 6 + (48 - 432 * ω) * b ^ 2 * x ^ 3 + 64 * b ^ 3

/-- `j = 0` Explicit Degree-7 CM Endomorphism `[2 - ω]` (`= [2]P - φ(P)`) & Conjugate Dual `[3 + ω]`
    (`= [2]P - φ^2(P)`, `(2 - ω)*(3 + ω) = 7`) Rational Maps on `y^2 = x^3 + b` over ANY `Field F`. -/
theorem j0_deg7_cm_endomorphism_2minusw_and_dual
    {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    ((2 - ω) * (3 + ω) = 7) ∧
    (∀ b x : F,
      (x ^ 3 + b) * (ny2mw ω b x) ^ 2 = (nx2mw ω b x) ^ 3 + b * (d2mw ω b x) ^ 6 ∧
      d2mw ω b (ω * x) = d2mw ω b x ∧
      nx2mw ω b (ω * x) = ω * nx2mw ω b x ∧
      ny2mw ω b (ω * x) = ny2mw ω b x) ∧
    (∀ b x y : F, y ^ 2 = x ^ 3 + b → y ≠ 0 → x ≠ 0 → d2mw ω b x ≠ 0 → 1 - ω ≠ 0 →
      let lam2 := 3 * x ^ 2 / (2 * y)
      let x2 := lam2 ^ 2 - 2 * x
      let y2 := lam2 * (x - x2) - y
      let lamA := (-y - y2) / (ω * x - x2)
      let x3 := lamA ^ 2 - x2 - ω * x
      let y3 := lamA * (x2 - x3) - y2
      x3 = nx2mw ω b x / (d2mw ω b x) ^ 2 ∧
      y3 = y * ny2mw ω b x / (d2mw ω b x) ^ 3) ∧
    (∀ b x y : F, y ^ 2 = x ^ 3 + b → y ≠ 0 → x ≠ 0 → d2mw (-1 - ω) b x ≠ 0 → 2 + ω ≠ 0 →
      let ω2 := -1 - ω
      let lam2 := 3 * x ^ 2 / (2 * y)
      let x2 := lam2 ^ 2 - 2 * x
      let y2 := lam2 * (x - x2) - y
      let lamA := (-y - y2) / (ω2 * x - x2)
      let x3 := lamA ^ 2 - x2 - ω2 * x
      let y3 := lamA * (x2 - x3) - y2
      (x ^ 3 + b) * (ny2mw ω2 b x) ^ 2 = (nx2mw ω2 b x) ^ 3 + b * (d2mw ω2 b x) ^ 6 ∧
      x3 = nx2mw ω2 b x / (d2mw ω2 b x) ^ 2 ∧
      y3 = y * ny2mw ω2 b x / (d2mw ω2 b x) ^ 3) := by
  have hcore : ∀ (w : F), w ^ 2 + w + 1 = 0 →
      (∀ b x : F,
        (x ^ 3 + b) * (ny2mw w b x) ^ 2 = (nx2mw w b x) ^ 3 + b * (d2mw w b x) ^ 6 ∧
        d2mw w b (w * x) = d2mw w b x ∧
        nx2mw w b (w * x) = w * nx2mw w b x ∧
        ny2mw w b (w * x) = ny2mw w b x) ∧
      (∀ b x y : F, y ^ 2 = x ^ 3 + b → y ≠ 0 → x ≠ 0 → d2mw w b x ≠ 0 → 1 - w ≠ 0 →
        let lam2 := 3 * x ^ 2 / (2 * y)
        let x2 := lam2 ^ 2 - 2 * x
        let y2 := lam2 * (x - x2) - y
        let lamA := (-y - y2) / (w * x - x2)
        let x3 := lamA ^ 2 - x2 - w * x
        let y3 := lamA * (x2 - x3) - y2
        x3 = nx2mw w b x / (d2mw w b x) ^ 2 ∧
        y3 = y * ny2mw w b x / (d2mw w b x) ^ 3) := by
    intro w hw
    have hw2 : w ^ 2 = -w - 1 := by
      calc w ^ 2 = (w ^ 2 + w + 1) - w - 1 := by ring
        _ = -w - 1 := by rw [hw]; ring
    have hw3 : w ^ 3 = 1 := by
      calc w ^ 3 = w * w ^ 2 := by ring
        _ = w * (-w - 1) := by rw [hw2]
        _ = -(w ^ 2 + w + 1) + 1 := by ring
        _ = 1 := by rw [hw]; ring
    have hcurv : ∀ b x : F,
        (x ^ 3 + b) * (ny2mw w b x) ^ 2 = (nx2mw w b x) ^ 3 + b * (d2mw w b x) ^ 6 := by
      intro b x
      apply sub_eq_zero.mp
      unfold ny2mw nx2mw d2mw
      have hw4 : w ^ 4 = w := by calc w ^ 4 = w ^ 3 * w := by ring
        _ = w := by rw [hw3, one_mul]
      have hw5 : w ^ 5 = -w - 1 := by calc w ^ 5 = w ^ 3 * w ^ 2 := by ring
        _ = -w - 1 := by rw [hw3, one_mul, hw2]
      have hw6 : w ^ 6 = 1 := by calc w ^ 6 = (w ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hw3, one_pow]
      ring_nf
      simp only [hw6, hw5, hw4, hw3, hw2]
      ring
    refine ⟨fun b x => ⟨hcurv b x, ?_, ?_, ?_⟩, ?_⟩
    · unfold d2mw; rw [mul_pow, hw3, one_mul]
    · unfold nx2mw
      have h3 : (w * x) ^ 3 = x ^ 3 := by rw [mul_pow, hw3, one_mul]
      have h6 : (w * x) ^ 6 = x ^ 6 := by rw [show (w * x) ^ 6 = ((w * x) ^ 3) ^ 2 by ring, h3]; ring
      rw [h3, h6]; ring
    · unfold ny2mw
      have h3 : (w * x) ^ 3 = x ^ 3 := by rw [mul_pow, hw3, one_mul]
      have h6 : (w * x) ^ 6 = x ^ 6 := by rw [show (w * x) ^ 6 = ((w * x) ^ 3) ^ 2 by ring, h3]; ring
      have h9 : (w * x) ^ 9 = x ^ 9 := by rw [show (w * x) ^ 9 = ((w * x) ^ 3) ^ 3 by ring, h3]; ring
      rw [h3, h6, h9]
    · intro b x y hyb hy hx hd h1w
      dsimp only
      have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
      have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
      have hy3 : y ^ 3 = y * (x ^ 3 + b) := by rw [show y ^ 3 = y * y ^ 2 by ring, hyb]
      have hy4 : y ^ 4 = (x ^ 3 + b) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hyb]
      have hy5 : y ^ 5 = y * (x ^ 3 + b) ^ 2 := by rw [show y ^ 5 = y * (y ^ 2) ^ 2 by ring, hyb]
      have hx2 : (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x = x * (x ^ 3 - 8 * b) / (4 * y ^ 2) := by
        field_simp [h2, h4, hy]
        simp only [hyb]
        ring
      have hy2 : 3 * x ^ 2 / (2 * y) * (x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)) - y =
          y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 4) := by
        rw [hx2]
        field_simp [h2, h4, h8, hy]
        simp only [hy5, hy4, hy3, hyb]
        ring
      have hden : w * x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x) =
          -(1 - w) * x * d2mw w b x / (4 * y ^ 2) := by
        rw [hx2]
        field_simp [h2, h4, hy]
        unfold d2mw
        simp only [hyb]
        ring_nf
        simp only [hw2]
        ring
      have hnum : -y - (3 * x ^ 2 / (2 * y) * (x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)) - y) =
          -9 * y * x ^ 3 * (x ^ 3 + 4 * b) / (8 * y ^ 4) := by
        rw [hy2]
        field_simp [h2, h4, h8, hy]
        simp only [hy5, hy4, hy3, hyb]
        ring
      have hlam : (-y - (3 * x ^ 2 / (2 * y) * (x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)) - y)) /
          (w * x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)) =
          9 * y * x ^ 2 * (x ^ 3 + 4 * b) / (2 * y ^ 2 * (1 - w) * d2mw w b x) := by
        rw [hnum, hden]
        field_simp [h2, h4, h8, hy, hx, hd, h1w]
        ring
      have hy6 : y ^ 6 = (x ^ 3 + b) ^ 3 := by rw [show y ^ 6 = (y ^ 2) ^ 3 by ring, hyb]
      have hw4 : w ^ 4 = w := by calc w ^ 4 = w ^ 3 * w := by ring
        _ = w := by rw [hw3, one_mul]
      have hw5 : w ^ 5 = -w - 1 := by calc w ^ 5 = w ^ 3 * w ^ 2 := by ring
        _ = -w - 1 := by rw [hw3, one_mul, hw2]
      have hw6 : w ^ 6 = 1 := by calc w ^ 6 = (w ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hw3, one_pow]
      have hx3 :
          ((-y - (3 * x ^ 2 / (2 * y) * (x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)) - y)) /
            (w * x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x))) ^ 2 -
          ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x) - w * x =
          nx2mw w b x / (d2mw w b x) ^ 2 := by
        rw [hlam, hx2]
        field_simp [h2, h4, hy, hd, h1w]
        unfold nx2mw d2mw
        ring_nf
        simp only [hy6, hy5, hy4, hy3, hyb, hw6, hw5, hw4, hw3, hw2]
        ring_nf
      refine ⟨hx3, ?_⟩
      rw [hx3, hlam, hy2, hx2]
      field_simp [h2, h4, h8, hy, hd, h1w]
      unfold nx2mw ny2mw d2mw
      ring_nf
      simp only [hy6, hy5, hy4, hy3, hyb, hw6, hw5, hw4, hw3, hw2]
      ring_nf
  have hω2_eq : (-1 - ω) ^ 2 + (-1 - ω) + 1 = 0 := by
    calc (-1 - ω) ^ 2 + (-1 - ω) + 1 = ω ^ 2 + ω + 1 := by ring
      _ = 0 := hω
  have hnorm7 : (2 - ω) * (3 + ω) = 7 := by
    calc (2 - ω) * (3 + ω) = 7 - (ω ^ 2 + ω + 1) := by ring
      _ = 7 := by rw [hω, sub_zero]
  refine ⟨hnorm7, (hcore ω hω).1, (hcore ω hω).2, ?_⟩
  intro b x y hyb hy hx hd h2w
  have h1w2 : 1 - (-1 - ω) ≠ 0 := by
    have : 1 - (-1 - ω) = 2 + ω := by ring
    rw [this]; exact h2w
  exact ⟨((hcore (-1 - ω) hω2_eq).1 b x).1,
         ((hcore (-1 - ω) hω2_eq).2 b x y hyb hy hx hd h1w2).1,
         ((hcore (-1 - ω) hω2_eq).2 b x y hyb hy hx hd h1w2).2⟩

end B64H_1
