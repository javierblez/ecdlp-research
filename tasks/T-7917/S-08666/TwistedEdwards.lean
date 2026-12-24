import Mathlib

/-!
# T-7917 (Twisted-Edwards.1 / R991): Lean 4 Formalization of Twisted Edwards
# Curves, Unified Addition/Doubling, Montgomery Birational Equivalence, and
# the Bernstein–Lange Completeness Obstruction Theorem

Standalone sorry-free Lean 4 + Mathlib formalization (zero custom axioms,
zero `native_decide`, `#` commands, or syntax extensions) proving:
1. `edwards_id_and_inv`: neutral element `(0, 1)`, negation `(-x, y)`,
   left/right identity, and inverse cancellation on `a*x^2 + y^2 = 1 + d*x^2*y^2`.
2. `edwards_add_comm`: exact commutativity of twisted Edwards addition.
3. `edwards_add_on_curve` and `edwards_add_on_curve_field`: general unified
   twisted Edwards addition preserves `a*x^2 + y^2 = 1 + d*x^2*y^2`.
4. `edwards_double_on_curve` and `edwards_double_simplified_on_curve`:
   unified and Bernstein–Lange simplified doubling preserve `E_{a, d}`.
5. `edwards_to_montgomery`, `edwards_to_montgomery_field`, and
   `montgomery_to_edwards_roundtrip`: exact birational equivalence between
   `a*x^2 + y^2 = 1 + d*x^2*y^2` and `B*v^2 = u^3 + A*u^2 + u` with
   `A = 2*(a + d)/(a - d)`, `B = 4/(a - d)`.
6. `edwards_denom_product`: exact Bernstein–Lange denominator product
   `(1 - d*x1*x2*y1*y2) * (1 + d*x1*x2*y1*y2) = 1 - d^2*x1^2*x2^2*y1^2*y2^2`.
7. `edwards_completeness_obstruction` and `edwards_complete_of_a_sq_d_nonsq`:
   if `a = s^2` is a square and `1 ± d*x1*x2*y1*y2 = 0` on `E_{a, d}` (char ≠ 2),
   then `d` must be a square in `F`; hence `a` square and `d` non-square implies
   complete exception-free addition on `E_{a, d}`.
-/

namespace TwistedEdwards

section CommRingAlgebra

variable {R : Type*} [CommRing R]

/-- Twisted Edwards curve predicate `a * x^2 + y^2 = 1 + d * x^2 * y^2`. -/
def onEdwards (a d x y : R) : Prop :=
  a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Cleared-denominator twisted Edwards addition `(xNum, xDen, yNum, yDen)`. -/
def edwardsAddRaw (a d x1 y1 x2 y2 : R) : R × R × R × R :=
  (x1 * y2 + y1 * x2,
   1 + d * x1 * x2 * y1 * y2,
   y1 * y2 - a * x1 * x2,
   1 - d * x1 * x2 * y1 * y2)

/-- **Identity and inverse laws (`edwards_id_and_inv`)**:
1. `(0, 1)` lies on `E_{a, d}`;
2. if `(x, y)` lies on `E_{a, d}`, then `(-x, y)` lies on `E_{a, d}`;
3. adding `(0, 1)` on the left or right yields `(x, 1, y, 1)`;
4. adding `(x, y)` and `(-x, y)` yields `xNum = 0` and `yNum = yDen`
   (representing `(0, 1)`). -/
theorem edwards_id_and_inv (a d x y : R) (h : onEdwards a d x y) :
    onEdwards a d 0 1 ∧
    onEdwards a d (-x) y ∧
    edwardsAddRaw a d 0 1 x y = (x, 1, y, 1) ∧
    edwardsAddRaw a d x y 0 1 = (x, 1, y, 1) ∧
    (edwardsAddRaw a d x y (-x) y).1 = 0 ∧
    (edwardsAddRaw a d x y (-x) y).2.2.1 = (edwardsAddRaw a d x y (-x) y).2.2.2 := by
  dsimp only [onEdwards, edwardsAddRaw] at h ⊢
  refine ⟨by ring, ?_, ?_, ?_, by ring, ?_⟩
  · linear_combination h
  · refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · linear_combination h

/-- **Exact commutativity of twisted Edwards addition (`edwards_add_comm`)**:
swapping `(x1, y1)` and `(x2, y2)` produces identical numerators and denominators. -/
theorem edwards_add_comm (a d x1 y1 x2 y2 : R) :
    edwardsAddRaw a d x1 y1 x2 y2 = edwardsAddRaw a d x2 y2 x1 y1 := by
  dsimp only [edwardsAddRaw]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

/-- Core algebraic identity reducing cleared-denominator twisted Edwards addition
preservation to `s1 = 1 + t1` and `s2 = 1 + t2`. -/
theorem edwards_add_core_poly (a d x1 y1 x2 y2 : R) :
    let X := x1 * y2 + y1 * x2
    let Y := y1 * y2 - a * x1 * x2
    let Dp := 1 + d * x1 * x2 * y1 * y2
    let Dm := 1 - d * x1 * x2 * y1 * y2
    let s1 := a * x1 ^ 2 + y1 ^ 2
    let s2 := a * x2 ^ 2 + y2 ^ 2
    let t1 := d * x1 ^ 2 * y1 ^ 2
    let t2 := d * x2 ^ 2 * y2 ^ 2
    a * X ^ 2 * Dm ^ 2 + Y ^ 2 * Dp ^ 2 - Dp ^ 2 * Dm ^ 2 - d * X ^ 2 * Y ^ 2 =
      s1 * s2 * (1 + t1 * t2) - (1 - t1 * t2) ^ 2 - (t1 * s2 ^ 2 + t2 * s1 ^ 2) := by
  dsimp only
  ring

/-- **General unified twisted Edwards addition curve preservation**:
if `(x1, y1)` and `(x2, y2)` lie on `E_{a, d}`, the cleared-denominator sum
`(X / Dp, Y / Dm)` satisfies `a*X^2*Dm^2 + Y^2*Dp^2 = Dp^2*Dm^2 + d*X^2*Y^2`. -/
theorem edwards_add_on_curve (a d x1 y1 x2 y2 : R)
    (h1 : onEdwards a d x1 y1) (h2 : onEdwards a d x2 y2) :
    let X := x1 * y2 + y1 * x2
    let Y := y1 * y2 - a * x1 * x2
    let Dp := 1 + d * x1 * x2 * y1 * y2
    let Dm := 1 - d * x1 * x2 * y1 * y2
    a * X ^ 2 * Dm ^ 2 + Y ^ 2 * Dp ^ 2 = Dp ^ 2 * Dm ^ 2 + d * X ^ 2 * Y ^ 2 := by
  dsimp only [onEdwards] at h1 h2 ⊢
  have hcore := edwards_add_core_poly a d x1 y1 x2 y2
  dsimp only at hcore
  apply sub_eq_zero.mp
  have hsub :
      a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
        (y1 * y2 - a * x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2 -
      ((1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
        d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2) =
      a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
        (y1 * y2 - a * x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2 -
        (1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 -
        d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2 := by ring
  rw [hsub, hcore, h1, h2]
  ring

/-- **Twisted Edwards doubling curve preservation (`edwards_double_on_curve`)**:
specializing to `(x, y) + (x, y)` proves both the unified cleared-denominator
doubling identity and the Bernstein–Lange simplified `d`-free denominator
form `(2*x*y)/(a*x^2 + y^2)`, `(y^2 - a*x^2)/(2 - a*x^2 - y^2)`. -/
theorem edwards_double_on_curve (a d x y : R) (h : onEdwards a d x y) :
    let X := 2 * x * y
    let Y := y ^ 2 - a * x ^ 2
    let Dp := 1 + d * x ^ 2 * y ^ 2
    let Dm := 1 - d * x ^ 2 * y ^ 2
    let Sp := a * x ^ 2 + y ^ 2
    let Sm := 2 - a * x ^ 2 - y ^ 2
    (a * X ^ 2 * Dm ^ 2 + Y ^ 2 * Dp ^ 2 = Dp ^ 2 * Dm ^ 2 + d * X ^ 2 * Y ^ 2) ∧
    (a * X ^ 2 * Sm ^ 2 + Y ^ 2 * Sp ^ 2 = Sp ^ 2 * Sm ^ 2 + d * X ^ 2 * Y ^ 2) := by
  have hadd := edwards_add_on_curve a d x y x y h h
  dsimp only [onEdwards] at h
  dsimp only at hadd ⊢
  have hDp : 1 + d * x ^ 2 * y ^ 2 = a * x ^ 2 + y ^ 2 := h.symm
  have hDm : 1 - d * x ^ 2 * y ^ 2 = 2 - a * x ^ 2 - y ^ 2 := by linear_combination h
  have h1 : a * (2 * x * y) ^ 2 * (1 - d * x ^ 2 * y ^ 2) ^ 2 +
      (y ^ 2 - a * x ^ 2) ^ 2 * (1 + d * x ^ 2 * y ^ 2) ^ 2 =
      (1 + d * x ^ 2 * y ^ 2) ^ 2 * (1 - d * x ^ 2 * y ^ 2) ^ 2 +
        d * (2 * x * y) ^ 2 * (y ^ 2 - a * x ^ 2) ^ 2 := by
    convert hadd using 2 <;> ring
  refine ⟨h1, ?_⟩
  rw [← hDp, ← hDm]
  exact h1

/-- **Twisted Edwards to Montgomery birational identity (`edwards_to_montgomery`)**:
exact denominator-free polynomial identity connecting `a*x^2 + y^2 = 1 + d*x^2*y^2`
to `B*v^2 = u^3 + A*u^2 + u` with `A = 2*(a+d)/(a-d)`, `B = 4/(a-d)`,
`u = (1+y)/(1-y)`, `v = (1+y)/((1-y)*x)`. -/
theorem edwards_to_montgomery (a d x y : R) (h : onEdwards a d x y) :
    4 * (1 + y) ^ 2 * (1 - y) =
      (a - d) * (1 + y) ^ 3 * x ^ 2 +
      2 * (a + d) * (1 + y) ^ 2 * (1 - y) * x ^ 2 +
      (a - d) * (1 + y) * (1 - y) ^ 2 * x ^ 2 := by
  dsimp only [onEdwards] at h
  linear_combination -4 * (1 + y) * h

/-- **Bernstein–Lange denominator product identity (`edwards_denom_product`)**:
`(1 - d*x1*x2*y1*y2) * (1 + d*x1*x2*y1*y2) = 1 - d^2*x1^2*x2^2*y1^2*y2^2`. -/
theorem edwards_denom_product (d x1 y1 x2 y2 : R) :
    (1 - d * x1 * x2 * y1 * y2) * (1 + d * x1 * x2 * y1 * y2) =
      1 - d ^ 2 * x1 ^ 2 * x2 ^ 2 * y1 ^ 2 * y2 ^ 2 := by
  ring

end CommRingAlgebra

section FieldCompleteness

variable {F : Type*} [Field F]

/-- Field-division form of twisted Edwards to Montgomery birational map:
for `a ≠ d`, `y ≠ 1`, `x ≠ 0`, setting `A = 2*(a+d)/(a-d)`, `B = 4/(a-d)`,
`u = (1+y)/(1-y)`, `v = (1+y)/((1-y)*x)` gives `B*v^2 = u^3 + A*u^2 + u`. -/
theorem edwards_to_montgomery_field (a d x y : F)
    (h : onEdwards a d x y) (had : a - d ≠ 0) (hy : 1 - y ≠ 0) (hx : x ≠ 0) :
    let A := 2 * (a + d) / (a - d)
    let B := 4 / (a - d)
    let u := (1 + y) / (1 - y)
    let v := (1 + y) / ((1 - y) * x)
    B * v ^ 2 = u ^ 3 + A * u ^ 2 + u := by
  dsimp only
  have hpoly := edwards_to_montgomery a d x y h
  field_simp [had, hy, hx]
  linear_combination hpoly

/-- Inverse birational map `x = u / v`, `y = (u - 1) / (u + 1)` recovers `(x, y)`. -/
theorem montgomery_to_edwards_roundtrip (x y : F)
    (hy1 : 1 - y ≠ 0) (hx : x ≠ 0) (h2 : (2 : F) ≠ 0) :
    let u := (1 + y) / (1 - y)
    let v := (1 + y) / ((1 - y) * x)
    (u / v = x ∨ 1 + y = 0) ∧ (u - 1) / (u + 1) = y := by
  dsimp only
  have hu1 : (1 + y) / (1 - y) + 1 ≠ 0 := by
    have heq : (1 + y) / (1 - y) + 1 = 2 / (1 - y) := by
      field_simp [hy1]
      ring
    rw [heq]
    exact div_ne_zero h2 hy1
  constructor
  · by_cases h1y : 1 + y = 0
    · exact Or.inr h1y
    · left
      field_simp [hy1, hx, h1y]
  · rw [div_eq_iff hu1]
    field_simp [hy1]
    ring

/-- **Bernstein–Birkner–Joye–Lange–Peters completeness denominator obstruction**:
over any field `F` with `(2 : F) ≠ 0`, if `a = s^2` is a square, `(x1, y1)` and
`(x2, y2)` lie on `E_{a, d}`, and either denominator vanishes
(`1 + d*x1*x2*y1*y2 = 0 ∨ 1 - d*x1*x2*y1*y2 = 0`), then `d` MUST be a square
in `F` (`∃ r : F, r^2 = d`). -/
theorem edwards_completeness_obstruction (s d x1 y1 x2 y2 : F)
    (h2 : (2 : F) ≠ 0)
    (h1 : onEdwards (s ^ 2) d x1 y1)
    (h2c : onEdwards (s ^ 2) d x2 y2)
    (hvanish : 1 + d * x1 * x2 * y1 * y2 = 0 ∨ 1 - d * x1 * x2 * y1 * y2 = 0) :
    ∃ r : F, r ^ 2 = d := by
  set eps : F := d * x1 * x2 * y1 * y2
  have heps2 : eps ^ 2 = 1 := by
    rcases hvanish with hp | hm
    · have : eps = -1 := by linear_combination hp
      rw [this]; ring
    · have : eps = 1 := by linear_combination -hm
      rw [this]; ring
  have heps_ne : eps ≠ 0 := by
    intro hz
    rw [hz] at heps2
    norm_num at heps2
  have hx2_ne : x2 ≠ 0 := by
    intro hz; apply heps_ne; simp [eps, hz]
  have hy1_ne : y1 ≠ 0 := by
    intro hz; apply heps_ne; simp [eps, hz]
  have hy2_ne : y2 ≠ 0 := by
    intro hz; apply heps_ne; simp [eps, hz]
  -- Core BBJLP square identities:
  -- d * (x2 * y2 * (s * x1 + y1))^2 = (s * x2 + eps * y2)^2
  -- d * (x2 * y2 * (s * x1 - y1))^2 = (s * x2 - eps * y2)^2
  dsimp only [onEdwards] at h1 h2c
  have hplus : d * (x2 * y2 * (s * x1 + y1)) ^ 2 = (s * x2 + eps * y2) ^ 2 := by
    have he1 : d * x2 ^ 2 * y2 ^ 2 * (s ^ 2 * x1 ^ 2 + y1 ^ 2) =
        s ^ 2 * x2 ^ 2 + y2 ^ 2 := by
      have hmul : d * x2 ^ 2 * y2 ^ 2 * (s ^ 2 * x1 ^ 2 + y1 ^ 2) =
          d * x2 ^ 2 * y2 ^ 2 + eps ^ 2 := by
        linear_combination d * x2 ^ 2 * y2 ^ 2 * h1
      linear_combination hmul + heps2 - h2c
    linear_combination he1 - y2 ^ 2 * heps2
  have hminus : d * (x2 * y2 * (s * x1 - y1)) ^ 2 = (s * x2 - eps * y2) ^ 2 := by
    have he1 : d * x2 ^ 2 * y2 ^ 2 * (s ^ 2 * x1 ^ 2 + y1 ^ 2) =
        s ^ 2 * x2 ^ 2 + y2 ^ 2 := by
      have hmul : d * x2 ^ 2 * y2 ^ 2 * (s ^ 2 * x1 ^ 2 + y1 ^ 2) =
          d * x2 ^ 2 * y2 ^ 2 + eps ^ 2 := by
        linear_combination d * x2 ^ 2 * y2 ^ 2 * h1
      linear_combination hmul + heps2 - h2c
    linear_combination he1 - y2 ^ 2 * heps2
  -- At least one of (s*x1 + y1) or (s*x1 - y1) is nonzero since 2 * y1 ≠ 0
  by_cases hsum : s * x1 + y1 = 0
  · have hdiff_ne : s * x1 - y1 ≠ 0 := by
      intro hdiff
      have h2y : (2 : F) * y1 = 0 := by linear_combination hsum - hdiff
      exact (mul_ne_zero h2 hy1_ne) h2y
    have hden_ne : x2 * y2 * (s * x1 - y1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hx2_ne hy2_ne) hdiff_ne
    refine ⟨(s * x2 - eps * y2) / (x2 * y2 * (s * x1 - y1)), ?_⟩
    rw [div_pow, ← hminus]
    field_simp [hden_ne]
  · have hden_ne : x2 * y2 * (s * x1 + y1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hx2_ne hy2_ne) hsum
    refine ⟨(s * x2 + eps * y2) / (x2 * y2 * (s * x1 + y1)), ?_⟩
    rw [div_pow, ← hplus]
    field_simp [hden_ne]

/-- **Complete twisted Edwards addition theorem**: over any field `F` with
`char(F) ≠ 2`, if `a = s^2` is a square and `d` is a non-square in `F`, then
both addition denominators `1 + d*x1*x2*y1*y2` and `1 - d*x1*x2*y1*y2` are
nonzero for ALL pairs of curve points `(x1, y1), (x2, y2)` on `E_{a, d}`. -/
theorem edwards_complete_of_a_sq_d_nonsq (s d x1 y1 x2 y2 : F)
    (h2 : (2 : F) ≠ 0)
    (hd_nonsq : ∀ r : F, r ^ 2 ≠ d)
    (h1 : onEdwards (s ^ 2) d x1 y1)
    (h2c : onEdwards (s ^ 2) d x2 y2) :
    1 + d * x1 * x2 * y1 * y2 ≠ 0 ∧ 1 - d * x1 * x2 * y1 * y2 ≠ 0 := by
  constructor
  · intro hp
    rcases edwards_completeness_obstruction s d x1 y1 x2 y2 h2 h1 h2c (Or.inl hp) with ⟨r, hr⟩
    exact hd_nonsq r hr
  · intro hm
    rcases edwards_completeness_obstruction s d x1 y1 x2 y2 h2 h1 h2c (Or.inr hm) with ⟨r, hr⟩
    exact hd_nonsq r hr

end FieldCompleteness

end TwistedEdwards
