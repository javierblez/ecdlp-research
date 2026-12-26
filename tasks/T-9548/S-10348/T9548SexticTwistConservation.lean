import Mathlib.Tactic

-- H2 (R976-2): Pairwise quadratic-twist and 6-fold sextic-twist group-order conservation.
--
-- Sextic-twist Frobenius trace family for E_b : y² = x³ + b with Frobenius π = L + M·ω
-- (ω² + ω + 1 = 0), tr(a + b·ω) = 2a - b:
--
--   T₀ = 2L - M   T₁ = L + M   T₂ = 2M - L   T₃ = -2L + M   T₄ = -L - M   T₅ = L - 2M
--
-- Opposite twists satisfy T_{k+3} = -T_k and ∑_{k=0}⁵ T_k = 0. With twoOrder(p, T) = 2(p + 1) - T:
--
--   twoOrder(p, T_k) + twoOrder(p, T_{k+3}) = 4(p + 1)   (k = 0, 1, 2)
--   ∑_{k=0}⁵ twoOrder(p, T_k) = 12(p + 1)
--
-- Pure ring identities over ℤ; no primality or norm assumption on p.

def r976_twoOrder (p T : ℤ) : ℤ := 2 * (p + 1) - T

def r976_trace0 (L M : ℤ) : ℤ := 2 * L - M
def r976_trace1 (L M : ℤ) : ℤ := L + M
def r976_trace2 (L M : ℤ) : ℤ := 2 * M - L
def r976_trace3 (L M : ℤ) : ℤ := -2 * L + M
def r976_trace4 (L M : ℤ) : ℤ := -L - M
def r976_trace5 (L M : ℤ) : ℤ := L - 2 * M

theorem r976_trace_sum_zero (L M : ℤ) :
    r976_trace0 L M + r976_trace1 L M + r976_trace2 L M + r976_trace3 L M + r976_trace4 L M + r976_trace5 L M = 0 := by
  simp [r976_trace0, r976_trace1, r976_trace2, r976_trace3, r976_trace4, r976_trace5]
  <;> ring

theorem r976_twoOrder_opposite0 (p L M : ℤ) :
    r976_twoOrder p (r976_trace0 L M) + r976_twoOrder p (r976_trace3 L M) = 4 * (p + 1) := by
  have h : r976_trace0 L M + r976_trace3 L M = 0 := by
    simp [r976_trace0, r976_trace3]
    <;> ring
  calc
    r976_twoOrder p (r976_trace0 L M) + r976_twoOrder p (r976_trace3 L M) =
        (2 * (p + 1) - r976_trace0 L M) + (2 * (p + 1) - r976_trace3 L M) := rfl
    _ = 4 * (p + 1) - (r976_trace0 L M + r976_trace3 L M) := by ring
    _ = 4 * (p + 1) - 0 := by rw [h]
    _ = 4 * (p + 1) := by ring

theorem r976_twoOrder_opposite1 (p L M : ℤ) :
    r976_twoOrder p (r976_trace1 L M) + r976_twoOrder p (r976_trace4 L M) = 4 * (p + 1) := by
  have h : r976_trace1 L M + r976_trace4 L M = 0 := by
    simp [r976_trace1, r976_trace4]
    <;> ring
  calc
    r976_twoOrder p (r976_trace1 L M) + r976_twoOrder p (r976_trace4 L M) =
        (2 * (p + 1) - r976_trace1 L M) + (2 * (p + 1) - r976_trace4 L M) := rfl
    _ = 4 * (p + 1) - (r976_trace1 L M + r976_trace4 L M) := by ring
    _ = 4 * (p + 1) - 0 := by rw [h]
    _ = 4 * (p + 1) := by ring

theorem r976_twoOrder_opposite2 (p L M : ℤ) :
    r976_twoOrder p (r976_trace2 L M) + r976_twoOrder p (r976_trace5 L M) = 4 * (p + 1) := by
  have h : r976_trace2 L M + r976_trace5 L M = 0 := by
    simp [r976_trace2, r976_trace5]
    <;> ring
  calc
    r976_twoOrder p (r976_trace2 L M) + r976_twoOrder p (r976_trace5 L M) =
        (2 * (p + 1) - r976_trace2 L M) + (2 * (p + 1) - r976_trace5 L M) := rfl
    _ = 4 * (p + 1) - (r976_trace2 L M + r976_trace5 L M) := by ring
    _ = 4 * (p + 1) - 0 := by rw [h]
    _ = 4 * (p + 1) := by ring

theorem r976_twoOrder_sixfold_sum (p L M : ℤ) :
    r976_twoOrder p (r976_trace0 L M) + r976_twoOrder p (r976_trace1 L M) + r976_twoOrder p (r976_trace2 L M) +
    r976_twoOrder p (r976_trace3 L M) + r976_twoOrder p (r976_trace4 L M) + r976_twoOrder p (r976_trace5 L M) =
    12 * (p + 1) := by
  have h₀ : r976_twoOrder p (r976_trace0 L M) + r976_twoOrder p (r976_trace3 L M) = 4 * (p + 1) :=
    r976_twoOrder_opposite0 p L M
  have h₁ : r976_twoOrder p (r976_trace1 L M) + r976_twoOrder p (r976_trace4 L M) = 4 * (p + 1) :=
    r976_twoOrder_opposite1 p L M
  have h₂ : r976_twoOrder p (r976_trace2 L M) + r976_twoOrder p (r976_trace5 L M) = 4 * (p + 1) :=
    r976_twoOrder_opposite2 p L M
  calc
    (r976_twoOrder p (r976_trace0 L M) + r976_twoOrder p (r976_trace1 L M) + r976_twoOrder p (r976_trace2 L M) +
      r976_twoOrder p (r976_trace3 L M) + r976_twoOrder p (r976_trace4 L M) + r976_twoOrder p (r976_trace5 L M))
      = (r976_twoOrder p (r976_trace0 L M) + r976_twoOrder p (r976_trace3 L M)) +
        (r976_twoOrder p (r976_trace1 L M) + r976_twoOrder p (r976_trace4 L M)) +
        (r976_twoOrder p (r976_trace2 L M) + r976_twoOrder p (r976_trace5 L M)) := by ring
    _ = 4 * (p + 1) + 4 * (p + 1) + 4 * (p + 1) := by rw [h₀, h₁, h₂]
    _ = 12 * (p + 1) := by ring
