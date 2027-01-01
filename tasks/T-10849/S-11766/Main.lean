import Mathlib

/-!
# ECDLP.R1025.H1 — Eisenstein Frobenius Cornacchia and sextic-twist trace-square conservation

For an Eisenstein integer `pi = u + v * omega` with `omega^2 + omega + 1 = 0`, the norm is
`N(u, v) = u^2 - u*v + v^2` and the Frobenius trace is `t = u + u_bar = 2*u - v`.

We prove, for arbitrary integers `u v : Z`:

1. Cornacchia CM norm identity: `4 * N(u,v) = t^2 + 3*v^2`.
2. Prime-order norm identity: `N(u,v) + 1 - t = N(u - 1, v)`.
3. Sextic-twist trace-square conservation across the three unsigned `G_6`-unit traces
   `t_0 = 2u - v`, `t_1 = u + v`, `t_2 = u - 2v`:
   `t_0^2 + t_1^2 + t_2^2 = 6 * N(u,v)`.

All proofs are pure integer ring identities: zero `sorry`, zero custom axioms.
-/

namespace ECDLP.R1025

/-- Eisenstein norm `N(u + v*omega) = u^2 - u*v + v^2`. -/
def eisenNorm (u v : ℤ) : ℤ := u^2 - u * v + v^2

/-- Eisenstein Frobenius trace `Tr(u + v*omega) = 2*u - v`. -/
def eisenTrace (u v : ℤ) : ℤ := 2 * u - v

/-- (1) Cornacchia CM norm identity: `4p = t^2 + 3v^2` for `p = N(u,v)`, `t = 2u - v`. -/
theorem cornacchia_norm_identity (u v : ℤ) :
    4 * eisenNorm u v = (eisenTrace u v) ^ 2 + 3 * v ^ 2 := by
  unfold eisenNorm eisenTrace
  ring

/-- (2) Prime-order norm identity: `p + 1 - t = N(pi - 1) = (u-1)^2 - (u-1)v + v^2`. -/
theorem prime_order_norm_identity (u v : ℤ) :
    eisenNorm u v + 1 - eisenTrace u v = (u - 1) ^ 2 - (u - 1) * v + v ^ 2 := by
  unfold eisenNorm eisenTrace
  ring

/-- (3) Sextic-twist trace-square conservation:
`(2u - v)^2 + (u + v)^2 + (u - 2v)^2 = 6 * N(u,v)`. -/
theorem sextic_trace_square_conservation (u v : ℤ) :
    (2 * u - v) ^ 2 + (u + v) ^ 2 + (u - 2 * v) ^ 2 = 6 * eisenNorm u v := by
  unfold eisenNorm
  ring

/-- Bundled statement of `ECDLP.R1025.H1`: all three identities hold for arbitrary
`u, v : Z`. -/
theorem H1 :
    ∀ u v : ℤ,
      (4 * eisenNorm u v = (eisenTrace u v) ^ 2 + 3 * v ^ 2) ∧
      (eisenNorm u v + 1 - eisenTrace u v
        = (u - 1) ^ 2 - (u - 1) * v + v ^ 2) ∧
      ((2 * u - v) ^ 2 + (u + v) ^ 2 + (u - 2 * v) ^ 2 = 6 * eisenNorm u v) := by
  intro u v
  exact ⟨cornacchia_norm_identity u v, prime_order_norm_identity u v,
    sextic_trace_square_conservation u v⟩

/-- Alternative bundled alias matching the task report naming convention. -/
theorem H1_proof :
    ∀ u v : ℤ,
      (4 * eisenNorm u v = (eisenTrace u v) ^ 2 + 3 * v ^ 2) ∧
      (eisenNorm u v + 1 - eisenTrace u v
        = (u - 1) ^ 2 - (u - 1) * v + v ^ 2) ∧
      ((2 * u - v) ^ 2 + (u + v) ^ 2 + (u - 2 * v) ^ 2 = 6 * eisenNorm u v) :=
  H1

/-- Specialization to the curve parameter situation: for a prime `p` represented as an
Eisenstein norm `p = N(u,v)`, the Frobenius trace `t = 2u - v` satisfies the Cornacchia
form `4p = t^2 + 3v^2`, and the `j = 0` prime-order norm `p + 1 - t` is again an
Eisenstein norm. -/
theorem curve_interpretation (u v : ℤ) :
    4 * eisenNorm u v = (2 * u - v) ^ 2 + 3 * v ^ 2 ∧
    eisenNorm u v + 1 - (2 * u - v) = eisenNorm (u - 1) v := by
  constructor
  · exact cornacchia_norm_identity u v
  · unfold eisenNorm
    ring

end ECDLP.R1025
