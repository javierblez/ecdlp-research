import Mathlib

namespace ECDLP.R1108

/-- Higher-order `m`-point decomposition collapse (`ECDLP.R1108.H3`).

For any `k : ℕ` (so `m = k + 3 ≥ 3`), factor-base size `F ≥ 1`,
relation-collection work `Wrel`, linear-algebra work `Wla`, per-instance
`m`-point decomposition cost `Tsolve`, and subgroup order `r`, if

* `Wrel * F^2 * F^k ≥ r * Tsolve`,
* `Tsolve ≥ F^k`, and
* `Wla ≥ F^2`,

then the total index-calculus work collapses to the `m = 3` square-root
envelope: `(Wrel + Wla)^2 ≥ 4 * r`. -/
theorem H3 (r F Wrel Wla Tsolve k : ℕ)
    (hF : 1 ≤ F)
    (hrel : Wrel * F ^ 2 * F ^ k ≥ r * Tsolve)
    (hsolve : Tsolve ≥ F ^ k)
    (hLA : Wla ≥ F ^ 2) :
    (Wrel + Wla) ^ 2 ≥ 4 * r := by
  have hFk : 0 < F ^ k := pow_pos hF k
  have hrel' : r * F ^ k ≤ Wrel * F ^ 2 * F ^ k := by
    exact le_trans (Nat.mul_le_mul_left r hsolve) hrel
  have hcancel : r ≤ Wrel * F ^ 2 :=
    Nat.le_of_mul_le_mul_right hrel' hFk
  have hprod : r ≤ Wrel * Wla := by
    have hmul : Wrel * F ^ 2 ≤ Wrel * Wla :=
      Nat.mul_le_mul_left Wrel hLA
    exact le_trans hcancel hmul
  have hamgm : 4 * (Wrel * Wla) ≤ (Wrel + Wla) ^ 2 := by
    have h : (4 : ℤ) * ((Wrel : ℤ) * (Wla : ℤ)) ≤
        ((Wrel : ℤ) + (Wla : ℤ)) ^ 2 := by
      nlinarith [sq_nonneg ((Wrel : ℤ) - (Wla : ℤ))]
    exact_mod_cast h
  have h4 : 4 * r ≤ 4 * (Wrel * Wla) := Nat.mul_le_mul_left 4 hprod
  exact le_trans h4 hamgm

/-- Combined statement alias for `ECDLP.R1108.H3`. -/
theorem main (r F Wrel Wla Tsolve k : ℕ)
    (hF : 1 ≤ F)
    (hrel : Wrel * F ^ 2 * F ^ k ≥ r * Tsolve)
    (hsolve : Tsolve ≥ F ^ k)
    (hLA : Wla ≥ F ^ 2) :
    (Wrel + Wla) ^ 2 ≥ 4 * r :=
  H3 r F Wrel Wla Tsolve k hF hrel hsolve hLA

end ECDLP.R1108
