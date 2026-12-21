import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R173_j0.2: Barreto-Naehrig Cornacchia CM Norm `4*p(x) = t(x)^2 + 3*(6*x^2 + 4*x + 1)^2`
Proves over any `CommRing R` that `4 * bnP x = (bnT x)^2 + 3 * (6*x^2 + 4*x + 1)^2`.
-/

def bnP {R : Type*} [CommRing R] (x : R) : R :=
  36 * x ^ 4 + 36 * x ^ 3 + 24 * x ^ 2 + 6 * x + 1

def bnT {R : Type*} [CommRing R] (x : R) : R :=
  6 * x ^ 2 + 1

theorem bn_cornacchia_norm {R : Type*} [CommRing R] (x : R) :
    4 * bnP x = (bnT x) ^ 2 + 3 * (6 * x ^ 2 + 4 * x + 1) ^ 2 := by
  unfold bnP bnT; ring
