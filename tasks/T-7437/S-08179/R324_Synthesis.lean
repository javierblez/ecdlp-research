import Mathlib.Tactic

namespace ECDLP.R324

section Synthesis

variable {F : Type*} [Field F]

/-- Twisted Edwards curve `a x^2 + y^2 = 1 + d x^2 y^2`. -/
def CurveEq (a d x y : F) : Prop :=
  a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Montgomery curve `B v^2 = u^3 + A u^2 + u`. -/
def MontEq (A B u v : F) : Prop :=
  B * v ^ 2 = u ^ 3 + A * u ^ 2 + u

def addXNum (x1 y1 x2 y2 : F) : F :=
  x1 * y2 + y1 * x2

def addYNum (a x1 y1 x2 y2 : F) : F :=
  y1 * y2 - a * x1 * x2

def addXDen (d x1 y1 x2 y2 : F) : F :=
  1 + d * x1 * x2 * y1 * y2

def addYDen (d x1 y1 x2 y2 : F) : F :=
  1 - d * x1 * x2 * y1 * y2

def addX (d x1 y1 x2 y2 : F) : F :=
  addXNum x1 y1 x2 y2 / addXDen d x1 y1 x2 y2

def addY (a d x1 y1 x2 y2 : F) : F :=
  addYNum a x1 y1 x2 y2 / addYDen d x1 y1 x2 y2

def mapX (u v : F) : F :=
  u / v

def mapY (u : F) : F :=
  (u - 1) / (u + 1)

/-- Complete unified twisted-Edwards addition closure under nonzero
denominators. -/
theorem H1 (a d x1 y1 x2 y2 : F)
    (h1 : CurveEq a d x1 y1) (h2 : CurveEq a d x2 y2)
    (hx : addXDen d x1 y1 x2 y2 ≠ 0)
    (hy : addYDen d x1 y1 x2 y2 ≠ 0) :
    CurveEq a d (addX d x1 y1 x2 y2) (addY a d x1 y1 x2 y2) := by
  unfold CurveEq at h1 h2 ⊢
  unfold addX addY addXNum addYNum
  field_simp [hx, hy]
  unfold addXDen addYDen
  linear_combination
    (-a^2*d*x1^2*x2^4*y2^2 - 2*a^2*x2^4*y2^2 + a^2*x2^4 +
      a*d^2*x1^2*x2^4*y2^4 - a*d*x1^2*x2^2*y2^4 -
      a*d*x2^4*y1^2*y2^2 + 2*a*d*x2^4*y2^4 - 2*a*x2^2*y2^4 +
      4*a*x2^2*y2^2 + d^3*x1^2*x2^4*y1^2*y2^4 +
      d^2*x2^4*y1^2*y2^4 - d^2*x2^4*y2^4 -
      d*x2^2*y1^2*y2^4 - 2*d*x2^2*y2^2 + y2^4) * h1 +
    (a^2*d*x1^4*x2^2*y2^2 + 2*a^2*x1^2*x2^2*y2^2 -
      a^2*x1^2*x2^2 - 2*a*d*x1^2*x2^2*y2^2 - a*x1^2*y2^2 +
      2*a*x2^2*y1^2*y2^2 - a*x2^2*y1^2 - 2*a*x2^2*y2^2 +
      a*x2^2 + d*x2^2*y1^4*y2^2 - 2*d*x2^2*y1^2*y2^2 +
      d*x2^2*y2^2 - y1^2*y2^2 + y2^2 + 1) * h2

/-- Montgomery-to-Edwards birational curve map. -/
theorem H2 (A B u v : F) (hB : B ≠ 0) (hv : v ≠ 0) (hu : u + 1 ≠ 0)
    (h : MontEq A B u v) :
    CurveEq ((A + 2) / B) ((A - 2) / B) (mapX u v) (mapY u) := by
  unfold MontEq at h
  unfold CurveEq mapX mapY
  field_simp [hB, hv, hu]
  linear_combination (-4 * u) * h

/-- Exact twisted-Edwards inversion and neutral element:
`(-x, y)` lies on the curve and adding it to `(x, y)` gives `(0, 1)`. -/
theorem H3 (a d x y : F) (h : CurveEq a d x y)
    (hx : addXDen d x y (-x) y ≠ 0)
    (hy : addYDen d x y (-x) y ≠ 0) :
    CurveEq a d (-x) y ∧
      addX d x y (-x) y = 0 ∧
      addY a d x y (-x) y = 1 := by
  have hx' : 1 - d * x ^ 2 * y ^ 2 ≠ 0 := by
    unfold addXDen at hx
    have heq : 1 + d * x * (-x) * y * y = 1 - d * x ^ 2 * y ^ 2 := by ring
    rwa [heq] at hx
  have hy' : 1 + d * x ^ 2 * y ^ 2 ≠ 0 := by
    unfold addYDen at hy
    have heq : 1 - d * x * (-x) * y * y = 1 + d * x ^ 2 * y ^ 2 := by ring
    rwa [heq] at hy
  refine ⟨?_, ?_, ?_⟩
  · unfold CurveEq at h ⊢
    linear_combination h
  · unfold addX addXNum addXDen
    field_simp [hx']
    ring
  · have hden : 1 + y ^ 2 * x ^ 2 * d ≠ 0 := by
      have heq : 1 + y ^ 2 * x ^ 2 * d = 1 + d * x ^ 2 * y ^ 2 := by ring
      rwa [heq]
    unfold addY addYNum addYDen
    unfold CurveEq at h
    field_simp [hden]
    linear_combination h

/-- `ECDLP.R324.main`: packages complete addition closure, the
Montgomery-to-Edwards birational map, and exact Edwards inversion to the
neutral element `(0,1)`. -/
theorem main :
    (∀ (a d x1 y1 x2 y2 : F),
      CurveEq a d x1 y1 → CurveEq a d x2 y2 →
      addXDen d x1 y1 x2 y2 ≠ 0 → addYDen d x1 y1 x2 y2 ≠ 0 →
      CurveEq a d (addX d x1 y1 x2 y2) (addY a d x1 y1 x2 y2)) ∧
    (∀ (A B u v : F), B ≠ 0 → v ≠ 0 → u + 1 ≠ 0 → MontEq A B u v →
      CurveEq ((A + 2) / B) ((A - 2) / B) (mapX u v) (mapY u)) ∧
    (∀ (a d x y : F), CurveEq a d x y →
      addXDen d x y (-x) y ≠ 0 → addYDen d x y (-x) y ≠ 0 →
      CurveEq a d (-x) y ∧
        addX d x y (-x) y = 0 ∧
        addY a d x y (-x) y = 1) := by
  constructor
  · intro a d x1 y1 x2 y2 h1 h2 hx hy
    exact H1 a d x1 y1 x2 y2 h1 h2 hx hy
  constructor
  · intro A B u v hB hv hu h
    exact H2 A B u v hB hv hu h
  · intro a d x y h hx hy
    exact H3 a d x y h hx hy

end Synthesis

end ECDLP.R324
