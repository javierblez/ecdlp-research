import Mathlib

/-!
# T-7919 companion: twisted Edwards completeness obstruction

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic
completeness criterion tested by `verify_t7919.py`:

1. `edwards_denom_product`: exact product identity of the two denominators;
2. `edwards_add_comm`: commutativity of cleared-denominator addition;
3. `edwards_completeness_obstruction`: if `a = s^2` and either denominator
   `1 ± d*x1*x2*y1*y2` vanishes on two points of `E_{a,d}` over a field of
   characteristic not 2, then `d` is a square;
4. `edwards_complete_of_square_a_nonsquare_d`: square `a` and non-square `d`
   imply both denominators never vanish on `E_{a,d}`;
5. `incomplete_control_ZMod101`: explicit small-field witness with `d = 1`
   square and `1 + d*x1*x2*y1*y2 = 0` at `(3,23)` and `(22,67)` over `ZMod 101`.
-/

namespace EdwardsCompleteness

section CommRingAlgebra

variable {R : Type*} [CommRing R]

/-- Twisted Edwards curve `a*x^2 + y^2 = 1 + d*x^2*y^2`. -/
def onCurve (a d x y : R) : Prop :=
  a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Cleared-denominator twisted Edwards addition tuple. -/
def edwardsAddRaw (a d x1 y1 x2 y2 : R) : R × R × R × R :=
  (x1 * y2 + y1 * x2,
   1 + d * x1 * x2 * y1 * y2,
   y1 * y2 - a * x1 * x2,
   1 - d * x1 * x2 * y1 * y2)

/-- Exact commutativity of cleared-denominator twisted Edwards addition. -/
theorem edwards_add_comm (a d x1 y1 x2 y2 : R) :
    edwardsAddRaw a d x1 y1 x2 y2 = edwardsAddRaw a d x2 y2 x1 y1 := by
  dsimp only [edwardsAddRaw]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

/-- Bernstein-Lange denominator product identity. -/
theorem edwards_denom_product (d x1 y1 x2 y2 : R) :
    (1 - d * x1 * x2 * y1 * y2) * (1 + d * x1 * x2 * y1 * y2) =
      1 - d ^ 2 * x1 ^ 2 * x2 ^ 2 * y1 ^ 2 * y2 ^ 2 := by
  ring

end CommRingAlgebra

section Completeness

variable {F : Type*} [Field F]

/-- Bernstein-Birkner-Joye-Lange-Peters completeness obstruction: if `a = s^2`
is a square and either addition denominator vanishes on two points of
`E_{a,d}` over a field with `2 ≠ 0`, then `d` must be a square in `F`. -/
theorem edwards_completeness_obstruction (s d x1 y1 x2 y2 : F)
    (h2 : (2 : F) ≠ 0)
    (h1 : onCurve (s ^ 2) d x1 y1)
    (h2c : onCurve (s ^ 2) d x2 y2)
    (hvanish : 1 + d * x1 * x2 * y1 * y2 = 0 ∨
      1 - d * x1 * x2 * y1 * y2 = 0) :
    ∃ r : F, r ^ 2 = d := by
  set eps : F := d * x1 * x2 * y1 * y2
  have heps2 : eps ^ 2 = 1 := by
    rcases hvanish with hp | hm
    · have : eps = -1 := by dsimp only [eps]; linear_combination hp
      rw [this]; ring
    · have : eps = 1 := by dsimp only [eps]; linear_combination -hm
      rw [this]; ring
  have heps_ne : eps ≠ 0 := by
    intro h0
    rw [h0] at heps2
    norm_num at heps2
  have hx2_ne : x2 ≠ 0 := by
    intro h0
    apply heps_ne
    dsimp only [eps]
    simp [h0]
  have hy1_ne : y1 ≠ 0 := by
    intro h0
    apply heps_ne
    dsimp only [eps]
    simp [h0]
  have hy2_ne : y2 ≠ 0 := by
    intro h0
    apply heps_ne
    dsimp only [eps]
    simp [h0]
  have hbase :
      d * x2 ^ 2 * y2 ^ 2 * (s ^ 2 * x1 ^ 2 + y1 ^ 2) =
        s ^ 2 * x2 ^ 2 + y2 ^ 2 := by
    have hmul : d * x2 ^ 2 * y2 ^ 2 * (s ^ 2 * x1 ^ 2 + y1 ^ 2) =
        d * x2 ^ 2 * y2 ^ 2 + eps ^ 2 := by
      dsimp only [onCurve] at h1
      dsimp only [eps]
      linear_combination d * x2 ^ 2 * y2 ^ 2 * h1
    dsimp only [onCurve] at h2c
    linear_combination hmul + heps2 - h2c
  have hplus :
      d * (x2 * y2 * (s * x1 + y1)) ^ 2 =
        (s * x2 + eps * y2) ^ 2 := by
    calc
      d * (x2 * y2 * (s * x1 + y1)) ^ 2 =
          d * x2 ^ 2 * y2 ^ 2 * (s ^ 2 * x1 ^ 2 + y1 ^ 2) +
            2 * eps * (s * x2 * y2) := by
        dsimp only [eps]
        ring
      _ = (s ^ 2 * x2 ^ 2 + y2 ^ 2) + 2 * eps * (s * x2 * y2) := by
        rw [hbase]
      _ = (s * x2 + eps * y2) ^ 2 := by
        linear_combination - (y2 ^ 2) * heps2
  have hminus :
      d * (x2 * y2 * (s * x1 - y1)) ^ 2 =
        (s * x2 - eps * y2) ^ 2 := by
    calc
      d * (x2 * y2 * (s * x1 - y1)) ^ 2 =
          d * x2 ^ 2 * y2 ^ 2 * (s ^ 2 * x1 ^ 2 + y1 ^ 2) -
            2 * eps * (s * x2 * y2) := by
        dsimp only [eps]
        ring
      _ = (s ^ 2 * x2 ^ 2 + y2 ^ 2) - 2 * eps * (s * x2 * y2) := by
        rw [hbase]
      _ = (s * x2 - eps * y2) ^ 2 := by
        linear_combination - (y2 ^ 2) * heps2
  by_cases hsum : s * x1 + y1 = 0
  · have hdiff_ne : s * x1 - y1 ≠ 0 := by
      intro hdiff
      have h2y : (2 : F) * y1 = 0 := by linear_combination hsum - hdiff
      exact (mul_ne_zero h2 hy1_ne) h2y
    have hden : x2 * y2 * (s * x1 - y1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hx2_ne hy2_ne) hdiff_ne
    refine ⟨(s * x2 - eps * y2) / (x2 * y2 * (s * x1 - y1)), ?_⟩
    rw [div_pow, ← hminus]
    field_simp [hden]
  · have hden : x2 * y2 * (s * x1 + y1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hx2_ne hy2_ne) hsum
    refine ⟨(s * x2 + eps * y2) / (x2 * y2 * (s * x1 + y1)), ?_⟩
    rw [div_pow, ← hplus]
    field_simp [hden]

/-- Completeness theorem: over any field `F` with `2 ≠ 0`, if `a = s^2` is a
square and `d` is a non-square, then neither addition denominator vanishes on
any pair of `E_{a,d}(F)` points. -/
theorem edwards_complete_of_square_a_nonsquare_d (s d x1 y1 x2 y2 : F)
    (h2 : (2 : F) ≠ 0)
    (hd_nonsq : ∀ r : F, r ^ 2 ≠ d)
    (h1 : onCurve (s ^ 2) d x1 y1)
    (h2c : onCurve (s ^ 2) d x2 y2) :
    1 + d * x1 * x2 * y1 * y2 ≠ 0 ∧
      1 - d * x1 * x2 * y1 * y2 ≠ 0 := by
  constructor
  · intro hp
    rcases edwards_completeness_obstruction s d x1 y1 x2 y2 h2 h1 h2c
      (Or.inl hp) with ⟨r, hr⟩
    exact hd_nonsq r hr
  · intro hm
    rcases edwards_completeness_obstruction s d x1 y1 x2 y2 h2 h1 h2c
      (Or.inr hm) with ⟨r, hr⟩
    exact hd_nonsq r hr

/-- Explicit incomplete-control witness over `ZMod 101` with `a = -1`, square
`d = 1`, and points `(3,23)` and `(22,67)` whose `1 + d*x1*x2*y1*y2` vanishes. -/
theorem incomplete_control_ZMod101 :
    let a : ZMod 101 := 100
    let d : ZMod 101 := 1
    let P1 : ZMod 101 × ZMod 101 := (3, 23)
    let P2 : ZMod 101 × ZMod 101 := (22, 67)
    onCurve a d P1.1 P1.2 ∧ onCurve a d P2.1 P2.2 ∧
      1 + d * P1.1 * P2.1 * P1.2 * P2.2 = 0 := by
  dsimp only [onCurve]
  decide

end Completeness

end EdwardsCompleteness
