import Mathlib.Tactic

/-!
# R976-1 / T-9547: sextic-twist Frobenius trace identities

For the six doubled sextic-twist traces

  T0 = 2L, T1 = L + 9M, T2 = -L + 9M,
  T3 = -2L, T4 = -L - 9M, T5 = L - 9M,

prove over the integers:

1. T0 + T1 + T2 + T3 + T4 + T5 = 0;
2. T0^2 + T1^2 + T2^2 + T3^2 + T4^2 + T5^2 = 12 (L^2 + 27 M^2).

Zero `sorry`, zero custom axioms; only standard Lean/Mathlib axioms.
-/

namespace ECDLP.R976

def T0 (L M : ℤ) : ℤ := 2 * L
def T1 (L M : ℤ) : ℤ := L + 9 * M
def T2 (L M : ℤ) : ℤ := -L + 9 * M
def T3 (L M : ℤ) : ℤ := -2 * L
def T4 (L M : ℤ) : ℤ := -L - 9 * M
def T5 (L M : ℤ) : ℤ := L - 9 * M

theorem trace_sum_zero (L M : ℤ) :
    T0 L M + T1 L M + T2 L M + T3 L M + T4 L M + T5 L M = 0 := by
  unfold T0 T1 T2 T3 T4 T5
  ring

theorem trace_sq_sum (L M : ℤ) :
    T0 L M ^ 2 + T1 L M ^ 2 + T2 L M ^ 2 + T3 L M ^ 2 +
        T4 L M ^ 2 + T5 L M ^ 2 =
      12 * (L ^ 2 + 27 * M ^ 2) := by
  unfold T0 T1 T2 T3 T4 T5
  ring

end ECDLP.R976