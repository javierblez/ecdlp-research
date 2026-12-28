import Mathlib.Tactic

namespace ECDLP.R1089

variable {K : Type*} [Field K]

/-- The Huff curve `H_{a,b}`: `a*x*(y^2-1) = b*y*(x^2-1)`. -/
def OnHuff (a b x y : K) : Prop :=
  a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)

/-- Parameter-free unified addition, x-coordinate. -/
def huffAddX (x1 y1 x2 y2 : K) : K :=
  (x1 + x2) * (1 + y1 * y2) / ((1 + x1 * x2) * (1 - y1 * y2))

/-- Parameter-free unified addition, y-coordinate. -/
def huffAddY (x1 y1 x2 y2 : K) : K :=
  (y1 + y2) * (1 + x1 * x2) / ((1 - x1 * x2) * (1 + y1 * y2))

lemma onHuff_neg (a b x y : K) (h : OnHuff a b x y) : OnHuff a b (-x) (-y) := by
  unfold OnHuff at h ⊢
  calc
    a * (-x) * ((-y) ^ 2 - 1) = -(a * x * (y ^ 2 - 1)) := by ring
    _ = -(b * y * (x ^ 2 - 1)) := by rw [h]
    _ = b * (-y) * ((-x) ^ 2 - 1) := by ring

lemma huffAdd_zero (x y : K) :
    huffAddX x y 0 0 = x ∧ huffAddY x y 0 0 = y := by
  unfold huffAddX huffAddY
  constructor <;> ring

lemma huffAdd_comm (x1 y1 x2 y2 : K)
    (h1 : 1 + x1 * x2 ≠ 0) (h2 : 1 - x1 * x2 ≠ 0)
    (h3 : 1 + y1 * y2 ≠ 0) (h4 : 1 - y1 * y2 ≠ 0) :
    huffAddX x1 y1 x2 y2 = huffAddX x2 y2 x1 y1 ∧
    huffAddY x1 y1 x2 y2 = huffAddY x2 y2 x1 y1 := by
  unfold huffAddX huffAddY
  constructor
  · field_simp [h1, h2, h3, h4]
    ring
  · field_simp [h1, h2, h3, h4]
    ring

lemma huffAdd_neg (x y : K) :
    huffAddX x y (-x) (-y) = 0 ∧ huffAddY x y (-x) (-y) = 0 := by
  unfold huffAddX huffAddY
  constructor <;> simp

lemma huffAdd_neg_neg (x1 y1 x2 y2 : K)
    (h1 : 1 + x1 * x2 ≠ 0) (h2 : 1 - x1 * x2 ≠ 0)
    (h3 : 1 + y1 * y2 ≠ 0) (h4 : 1 - y1 * y2 ≠ 0) :
    huffAddX (-x1) (-y1) (-x2) (-y2) = -huffAddX x1 y1 x2 y2 ∧
    huffAddY (-x1) (-y1) (-x2) (-y2) = -huffAddY x1 y1 x2 y2 := by
  unfold huffAddX huffAddY
  constructor
  · field_simp [h1, h2, h3, h4]
    ring
  · field_simp [h1, h2, h3, h4]
    ring

lemma huffAdd_closure (a b : K) {x1 y1 x2 y2 : K}
    (h1 : OnHuff a b x1 y1) (h2 : OnHuff a b x2 y2)
    (hD1 : 1 + x1 * x2 ≠ 0) (hD2 : 1 - x1 * x2 ≠ 0)
    (hD3 : 1 + y1 * y2 ≠ 0) (hD4 : 1 - y1 * y2 ≠ 0) :
    OnHuff a b (huffAddX x1 y1 x2 y2) (huffAddY x1 y1 x2 y2) := by
  unfold OnHuff huffAddX huffAddY at *
  field_simp [hD1, hD2, hD3, hD4]
  linear_combination (-(-x1*y1*x2^3*y2^3 + x1*y1*x2^3*y2 + x1*y1*x2*y2^3 + 3*x1*y1*x2*y2 + x1*x2^3*y2^2 - x1*x2^3 + 3*x1*x2*y2^2 + x1*x2 + y1*x2^2*y2^3 + 3*y1*x2^2*y2 - y1*y2^3 + y1*y2 + 3*x2^2*y2^2 + x2^2 + y2^2 - 1)) * h1 + (x1^3*y1^3*x2*y2 - x1^3*y1^2*x2 - x1^3*y1*x2*y2 + x1^3*x2 - x1^2*y1^3*y2 - 3*x1^2*y1^2 - 3*x1^2*y1*y2 - x1^2 - x1*y1^3*x2*y2 - 3*x1*y1^2*x2 - 3*x1*y1*x2*y2 - x1*x2 + y1^3*y2 - y1^2 - y1*y2 + 1) * h2

/-- Main theorem `ECDLP.R1089.H1`: the seven requested properties of the
parameter-free Huff addition law, over an arbitrary field. -/
theorem H1 (K : Type*) [Field K] (a b : K) :
    OnHuff a b 0 0 ∧
    (∀ x y, OnHuff a b x y → OnHuff a b (-x) (-y)) ∧
    (∀ x1 y1 x2 y2, OnHuff a b x1 y1 → OnHuff a b x2 y2 →
      1 + x1 * x2 ≠ 0 → 1 - x1 * x2 ≠ 0 →
      1 + y1 * y2 ≠ 0 → 1 - y1 * y2 ≠ 0 →
      OnHuff a b (huffAddX x1 y1 x2 y2) (huffAddY x1 y1 x2 y2)) ∧
    (∀ x y : K, huffAddX x y 0 0 = x ∧ huffAddY x y 0 0 = y) ∧
    (∀ x1 y1 x2 y2 : K,
      1 + x1 * x2 ≠ 0 → 1 - x1 * x2 ≠ 0 →
      1 + y1 * y2 ≠ 0 → 1 - y1 * y2 ≠ 0 →
      huffAddX x1 y1 x2 y2 = huffAddX x2 y2 x1 y1 ∧
      huffAddY x1 y1 x2 y2 = huffAddY x2 y2 x1 y1) ∧
    (∀ x y : K, 1 - x ^ 2 ≠ 0 → 1 - y ^ 2 ≠ 0 →
      huffAddX x y (-x) (-y) = 0 ∧ huffAddY x y (-x) (-y) = 0) ∧
    (∀ x1 y1 x2 y2 : K,
      1 + x1 * x2 ≠ 0 → 1 - x1 * x2 ≠ 0 →
      1 + y1 * y2 ≠ 0 → 1 - y1 * y2 ≠ 0 →
      huffAddX (-x1) (-y1) (-x2) (-y2) = -huffAddX x1 y1 x2 y2 ∧
      huffAddY (-x1) (-y1) (-x2) (-y2) = -huffAddY x1 y1 x2 y2) := by
  constructor
  · -- (1) neutral element on the curve
    unfold OnHuff
    ring
  constructor
  · -- (2) negation preserves the curve
    intro x y h
    exact onHuff_neg a b x y h
  constructor
  · -- (3) closure of unified addition
    intro x1 y1 x2 y2 h1 h2 hD1 hD2 hD3 hD4
    exact huffAdd_closure a b h1 h2 hD1 hD2 hD3 hD4
  constructor
  · -- (4) identity
    intro x y
    exact huffAdd_zero x y
  constructor
  · -- (5) commutativity
    intro x1 y1 x2 y2 hD1 hD2 hD3 hD4
    exact huffAdd_comm x1 y1 x2 y2 hD1 hD2 hD3 hD4
  constructor
  · -- (6) inverse
    intro x y hx hy
    exact huffAdd_neg x y
  · -- (7) negation-equivariance
    intro x1 y1 x2 y2 hD1 hD2 hD3 hD4
    exact huffAdd_neg_neg x1 y1 x2 y2 hD1 hD2 hD3 hD4

end ECDLP.R1089
