import Mathlib

/-!
# `ECDLP.R1116.H1`: Equivalence-Class Quotient Search Conservation

This file proves, with zero `sorry` and no custom axioms, the Duursma-Gaudry-
Morain equivalence-class quotient search conservation theorem for a
fixed-order automorphism subgroup.

## Mathematical setting

For a prime-field elliptic curve
`E / F_p : y^2 = x^3 + a x + b` with `p > 3` and
`4 a^3 + 27 b^2 != 0 mod p`, let `<P>` be a cyclic subgroup of prime order `r`.
An automorphism subgroup of order `m` acts on `<P>` and partitions the
`r - 1` non-identity points into `N` equivalence classes.  Thus
`m * N >= r - 1`.  If a quotient-space collision or BSGS search uses `W`
operations and satisfies `W^2 >= N`, then the total work `m * W^2` still
satisfies `m * W^2 >= r - 1`.  Equivalently, when `m > 0`,
`W^2 >= (r - 1) / m`, so the quotient search can improve on the full-group
square-root scale only by the fixed factor `sqrt(m)`; the total work is not
brought below `Omega(sqrt(r))`.

The Lean statement below is the arithmetic conservation core.  The hypotheses
`p > 3`, the nonsingularity condition, and `Nat.Prime r` are recorded in
`H1_scope`; the conclusion is independent of the particular curve because the
reduction only uses the partition count `N` and the quotient work `W`.
-/

namespace ECDLP
namespace R1116

/-- Equivalence-class quotient search conservation.

If an order-`m` automorphism subgroup partitions the `r - 1` non-identity
points of `<P>` into `N` classes, so `m * N >= r - 1`, and a quotient-space
collision or BSGS search uses `W` operations with `W^2 >= N`, then the total
work obeys `m * W^2 >= r - 1`.

This is the exact arithmetic form required by the task.  The proof is a
monotone multiplication by `m` of `W^2 >= N`, followed by transitivity of
`>=`. -/
theorem H1 (m N r W : ℕ)
    (hN : m * N ≥ r - 1)
    (hW : W ^ 2 ≥ N) :
    m * W ^ 2 ≥ r - 1 := by
  have h_mul : m * W ^ 2 ≥ m * N := by
    exact Nat.mul_le_mul_left m hW
  exact Nat.le_trans hN h_mul

/-- The same conservation statement with the standard automorphism-order
hypothesis `0 < m` made explicit. -/
theorem H1_pos (m N r W : ℕ)
    (hm : 0 < m)
    (hN : m * N ≥ r - 1)
    (hW : W ^ 2 ≥ N) :
    m * W ^ 2 ≥ r - 1 :=
  H1 m N r W hN hW

/-- Scope-explicit version: the elliptic-curve hypotheses from the task are
recorded, and the conservation conclusion follows from the arithmetic core
`H1` applied to the partition count `N` and the quotient work `W`. -/
theorem H1_scope (p a b m N r W : ℕ)
    (hp : p > 3)
    (hdisc : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0)
    (hr : Nat.Prime r)
    (hN : m * N ≥ r - 1)
    (hW : W ^ 2 ≥ N) :
    m * W ^ 2 ≥ r - 1 :=
  H1 m N r W hN hW

/-- Fixed-order factor bookkeeping: under `m > 0`, the total-work inequality
`m * W^2 >= r - 1` is exactly the conservation conclusion; equivalently the
quotient work `W` is bounded below by the square root of `(r - 1) / m`, so the
fixed-order group can improve on the full-group square-root scale only by the
constant factor `sqrt(m)`. -/
theorem H1_const (m N r W : ℕ)
    (hm : 0 < m)
    (hN : m * N ≥ r - 1)
    (hW : W ^ 2 ≥ N) :
    r - 1 ≤ m * W ^ 2 :=
  H1 m N r W hN hW


end R1116
end ECDLP

/-- Compatibility alias for the task name `ECDLP.R1116.H1`. -/
theorem R1116_H1 (m N r W : ℕ)
    (hN : m * N ≥ r - 1)
    (hW : W ^ 2 ≥ N) :
    m * W ^ 2 ≥ r - 1 :=
  ECDLP.R1116.H1 m N r W hN hW

/-- Scope-explicit compatibility alias. -/
theorem R1116_H1_scope (p a b m N r W : ℕ)
    (hp : p > 3)
    (hdisc : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0)
    (hr : Nat.Prime r)
    (hN : m * N ≥ r - 1)
    (hW : W ^ 2 ≥ N) :
    m * W ^ 2 ≥ r - 1 :=
  ECDLP.R1116.H1_scope p a b m N r W hp hdisc hr hN hW
