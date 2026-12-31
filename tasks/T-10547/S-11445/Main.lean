import Mathlib

/-!
# ECDLP.R1108.H1: Index-Calculus Factor-Base vs. Linear-Algebra Balance Barrier

This file formalizes the algebraic balance barrier for index-calculus
decompositions on a prime-order subgroup of order `r`.

The model has three nonnegative integer parameters:
* `F`    : factor-base size, with `F >= 1`;
* `Wrel` : relation-collection work;
* `Wla`  : sparse linear-algebra work, with `Wla >= F^2`.

For `m`-point decomposition the relation-collection condition is
`F^(m-1) * Wrel >= r`.  The two barriers are:

1. `m = 2` (`F * Wrel >= r`):
   `4 * (Wrel + Wla)^3 >= 27 * r^2`, hence total work is `Omega(r^(2/3))`.
2. `m = 3` (`F^2 * Wrel >= r`):
   `(Wrel + Wla)^2 >= 4 * r`, hence total work is `Omega(sqrt(r))`.

All inequalities are proved over the natural numbers using exact algebraic
identities; no analytic or heuristic assumptions are used.
-/

namespace ECDLP.R1108

/-- Two-variable AM-GM inequality in natural numbers:
`4 * a * b <= (a + b)^2` for all `a, b : Nat`. -/
private lemma amgm_sq (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
  have hcast : ((4 * a * b : ℕ) : ℤ) ≤ (((a + b) ^ 2 : ℕ) : ℤ) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

/-- One-variable cubic balance identity in natural numbers:
`27 * t * w^2 <= 4 * (w + t)^3` for all `t, w : Nat`.

The exact signed identity is
`4 * (w + t)^3 - 27 * t * w^2 = (w - 2*t)^2 * (4*w + t)`,
whose right-hand side is nonnegative. -/
private lemma cubic_balance (t w : ℕ) : 27 * t * w ^ 2 ≤ 4 * (w + t) ^ 3 := by
  have hsq : (0 : ℤ) ≤ ((w : ℤ) - 2 * (t : ℤ)) ^ 2 := sq_nonneg _
  have hlin : (0 : ℤ) ≤ 4 * (w : ℤ) + (t : ℤ) := by positivity
  have hprod : (0 : ℤ) ≤ ((w : ℤ) - 2 * (t : ℤ)) ^ 2 * (4 * (w : ℤ) + (t : ℤ)) :=
    mul_nonneg hsq hlin
  have hid : 4 * ((w : ℤ) + (t : ℤ)) ^ 3 - 27 * (t : ℤ) * (w : ℤ) ^ 2
      = ((w : ℤ) - 2 * (t : ℤ)) ^ 2 * (4 * (w : ℤ) + (t : ℤ)) := by
    ring
  have hcast : ((27 * t * w ^ 2 : ℕ) : ℤ) ≤ ((4 * (w + t) ^ 3 : ℕ) : ℤ) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

/-- `m = 2` barrier: under `F >= 1`, `F * Wrel >= r`, and `Wla >= F^2`,
the total work satisfies `4 * (Wrel + Wla)^3 >= 27 * r^2`. -/
theorem H1_two_point (r F Wrel Wla : ℕ)
    (_hF : 1 ≤ F) (hrel : F * Wrel ≥ r) (hLA : Wla ≥ F ^ 2) :
    4 * (Wrel + Wla) ^ 3 ≥ 27 * r ^ 2 := by
  have hcubic := cubic_balance (F ^ 2) Wrel
  have hrel2 : 27 * r ^ 2 ≤ 27 * (F * Wrel) ^ 2 := by
    exact Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hrel 2)
  have hsqeq : 27 * (F ^ 2) * Wrel ^ 2 = 27 * (F * Wrel) ^ 2 := by ring
  have hmono : Wrel + F ^ 2 ≤ Wrel + Wla := Nat.add_le_add_left hLA Wrel
  have hpow : (Wrel + F ^ 2) ^ 3 ≤ (Wrel + Wla) ^ 3 :=
    Nat.pow_le_pow_left hmono 3
  have hfour : 4 * (Wrel + F ^ 2) ^ 3 ≤ 4 * (Wrel + Wla) ^ 3 :=
    Nat.mul_le_mul_left 4 hpow
  calc
    27 * r ^ 2 ≤ 27 * (F * Wrel) ^ 2 := hrel2
    _ = 27 * (F ^ 2) * Wrel ^ 2 := by rw [hsqeq]
    _ ≤ 4 * (Wrel + F ^ 2) ^ 3 := hcubic
    _ ≤ 4 * (Wrel + Wla) ^ 3 := hfour

/-- `m = 3` barrier: under `F^2 * Wrel >= r` and `Wla >= F^2`,
the total work satisfies `(Wrel + Wla)^2 >= 4 * r`. -/
theorem H1_three_point (r F Wrel Wla : ℕ)
    (hrel : F ^ 2 * Wrel ≥ r) (hLA : Wla ≥ F ^ 2) :
    (Wrel + Wla) ^ 2 ≥ 4 * r := by
  have hamgm := amgm_sq (F ^ 2) Wrel
  have hmono : F ^ 2 + Wrel ≤ Wrel + Wla := by omega
  have hpow : (F ^ 2 + Wrel) ^ 2 ≤ (Wrel + Wla) ^ 2 :=
    Nat.pow_le_pow_left hmono 2
  have hfour : 4 * r ≤ 4 * (F ^ 2 * Wrel) :=
    Nat.mul_le_mul_left 4 hrel
  calc
    4 * r ≤ 4 * (F ^ 2 * Wrel) := hfour
    _ = 4 * (F ^ 2) * Wrel := by ring
    _ ≤ (F ^ 2 + Wrel) ^ 2 := hamgm
    _ ≤ (Wrel + Wla) ^ 2 := hpow

/-- Target theorem `ECDLP.R1108.H1`: the shared factor-base and
linear-algebra hypotheses imply both index-calculus balance barriers. -/
theorem H1 (r F Wrel Wla : ℕ) (hF : 1 ≤ F) (hLA : Wla ≥ F ^ 2) :
    (F * Wrel ≥ r → 4 * (Wrel + Wla) ^ 3 ≥ 27 * r ^ 2) ∧
    (F ^ 2 * Wrel ≥ r → (Wrel + Wla) ^ 2 ≥ 4 * r) := by
  constructor
  · intro h2
    exact H1_two_point r F Wrel Wla hF h2 hLA
  · intro h3
    exact H1_three_point r F Wrel Wla h3 hLA

end ECDLP.R1108
