import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R173_j0.1: Barreto-Naehrig Pairing-Friendly Curve Order Identity `n(x) = p(x) + 1 - t(x)`
Proves over any `CommRing R` that the BN polynomials satisfy `bnN x = bnP x + 1 - bnT x`.
-/

def bnP {R : Type*} [CommRing R] (x : R) : R :=
  36 * x ^ 4 + 36 * x ^ 3 + 24 * x ^ 2 + 6 * x + 1

def bnT {R : Type*} [CommRing R] (x : R) : R :=
  6 * x ^ 2 + 1

def bnN {R : Type*} [CommRing R] (x : R) : R :=
  36 * x ^ 4 + 36 * x ^ 3 + 18 * x ^ 2 + 6 * x + 1

theorem bn_order_poly_id {R : Type*} [CommRing R] (x : R) :
    bnN x = bnP x + 1 - bnT x := by
  unfold bnN bnP bnT; ring
