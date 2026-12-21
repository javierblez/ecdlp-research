import Mathlib.Tactic.Ring

namespace B01A_2

/-- Cleared-denominator birational transfer from twisted Edwards `a*x^2 + y^2 = 1 + d*x^2*y^2`
    to Montgomery `B*v^2 = u^3 + A*u^2 + u` with `A = 2*(a+d)/(a-d)`, `B = 4/(a-d)` and
    `u = (1+y)/(1-y)`, `v = (1+y)/((1-y)*x)`. -/
theorem edwards_to_montgomery_cleared {R : Type*} [CommRing R] (a d x y : R)
    (he : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    4 * (1 + y) ^ 2 * (1 - y) =
      x ^ 2 * ((a - d) * (1 + y) ^ 3 +
               2 * (a + d) * (1 + y) ^ 2 * (1 - y) +
               (a - d) * (1 + y) * (1 - y) ^ 2) := by
  have h1 : a * x ^ 2 - d * x ^ 2 * y ^ 2 = 1 - y ^ 2 := by
    have hsub := congrArg (fun t => t - y ^ 2 - d * x ^ 2 * y ^ 2) he
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsub
  calc
    4 * (1 + y) ^ 2 * (1 - y) = 4 * (1 + y) * (1 - y ^ 2) := by ring
    _ = 4 * (1 + y) * (a * x ^ 2 - d * x ^ 2 * y ^ 2) := by rw [← h1]
    _ = x ^ 2 * ((a - d) * (1 + y) ^ 3 +
                 2 * (a + d) * (1 + y) ^ 2 * (1 - y) +
                 (a - d) * (1 + y) * (1 - y) ^ 2) := by ring

/-- Exact discriminant transfer identity: `(a-d)^2 * (A^2 - 4) = 16*a*d`, showing that
    Montgomery smoothness `A^2 != 4` matches twisted Edwards non-degeneracy `a*d != 0`. -/
theorem edwards_montgomery_disc_transfer {R : Type*} [CommRing R] (a d : R) :
    (2 * (a + d)) ^ 2 - 4 * (a - d) ^ 2 = 16 * a * d := by
  ring

end B01A_2
