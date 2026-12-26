import Mathlib.Tactic

-- H3 (R976-3): Cornacchia group-order formula and Eisenstein norm identity.
--
-- Sextic-twist Frobenius traces for the j = 0 CM curve with Cornacchia
-- decomposition 4*p = L^2 + 27*M^2:
--   T_0 = 2*L, T_1 = L + 9*M, T_2 = -L + 9*M, T_3 = -2*L,
--   T_4 = -L - 9*M, T_5 = L - 9*M
-- Opposite twists satisfy T_{k+3} = -T_k and the trace sum vanishes.
-- With twoOrder(p, T) = 2*(p+1) - T (twice the group order N = p+1 - T/2),
-- the Cornacchia identity 2*twoOrder(p, T_0(L,M)) = (L-2)^2 + 27*M^2
-- and the Eisenstein norm identity 4*(a^2 - a*b + b^2) = (2*a - b)^2 + 3*b^2
-- follow by pure ring arithmetic over the integers.

def r976_twoOrder (p T : ℤ) : ℤ := 2 * (p + 1) - T

def r976_trace0 (L M : ℤ) : ℤ := 2 * L
def r976_trace1 (L M : ℤ) : ℤ := L + 9 * M
def r976_trace2 (L M : ℤ) : ℤ := -L + 9 * M
def r976_trace3 (L M : ℤ) : ℤ := -2 * L
def r976_trace4 (L M : ℤ) : ℤ := -L - 9 * M
def r976_trace5 (L M : ℤ) : ℤ := L - 9 * M

theorem r976_trace_sum_zero (L M : ℤ) :
    r976_trace0 L M + r976_trace1 L M + r976_trace2 L M + r976_trace3 L M +
      r976_trace4 L M + r976_trace5 L M = 0 := by
  unfold r976_trace0 r976_trace1 r976_trace2 r976_trace3 r976_trace4 r976_trace5
  ring

theorem r976_trace_opposite0 (L M : ℤ) : r976_trace0 L M + r976_trace3 L M = 0 := by
  unfold r976_trace0 r976_trace3
  ring

theorem r976_trace_opposite1 (L M : ℤ) : r976_trace1 L M + r976_trace4 L M = 0 := by
  unfold r976_trace1 r976_trace4
  ring

theorem r976_trace_opposite2 (L M : ℤ) : r976_trace2 L M + r976_trace5 L M = 0 := by
  unfold r976_trace2 r976_trace5
  ring

theorem r976_trace_second_moment (L M : ℤ) :
    r976_trace0 L M ^ 2 + r976_trace1 L M ^ 2 + r976_trace2 L M ^ 2 +
      r976_trace3 L M ^ 2 + r976_trace4 L M ^ 2 + r976_trace5 L M ^ 2 = 12 * (L^2 + 27 * M^2) := by
  unfold r976_trace0 r976_trace1 r976_trace2 r976_trace3 r976_trace4 r976_trace5
  ring

theorem r976_cornacchia (p L M : ℤ) (h : 4 * p = L^2 + 27 * M^2) :
    2 * r976_twoOrder p (r976_trace0 L M) = (L - 2)^2 + 27 * M^2 := by
  unfold r976_twoOrder r976_trace0
  nlinarith [h]

theorem r976_eisenstein_norm (a b : ℤ) :
    4 * (a^2 - a*b + b^2) = (2*a - b)^2 + 3 * b^2 := by
  ring

theorem r976_h3 (p L M a b : ℤ) (h : 4 * p = L^2 + 27 * M^2) :
    (2 * r976_twoOrder p (r976_trace0 L M) = (L - 2)^2 + 27 * M^2) ∧
      (4 * (a^2 - a*b + b^2) = (2*a - b)^2 + 3 * b^2) := by
  constructor
  · exact r976_cornacchia p L M h
  · exact r976_eisenstein_norm a b
