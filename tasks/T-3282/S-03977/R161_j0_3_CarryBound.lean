import Mathlib.Tactic.Linarith

/-!
# R161_j0.3: Pseudo-Mersenne Solinas 2-Fold Carry Upper Bound y_hi ≤ c
Over `ℤ`, if `0 < B`, `0 ≤ xlo < B`, `xhi < B`, `0 < c`, `0 ≤ ylo`, and
`ylo + B * yhi = xlo + c * xhi`, then `yhi ≤ c`.
-/

theorem solinas_fold_carry_bound (B c xlo xhi ylo yhi : ℤ)
    (hB : 0 < B) (hx0 : 0 ≤ xlo) (hx1 : xlo < B) (hx2 : xhi < B)
    (hc : 0 < c) (hy0 : 0 ≤ ylo) (hy : ylo + B * yhi = xlo + c * xhi) :
    yhi ≤ c := by
  have h1 : xlo + c * xhi < (c + 1) * B := by nlinarith
  have h2 : B * yhi < (c + 1) * B := by linarith
  nlinarith
