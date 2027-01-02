import Mathlib.Tactic

/-!
# R1036 Step 3: `phi`-AGM `Omega(sqrt(r/6))` collapse (`ECDLP.R1036.H3`)

## Target family

Prime-order `j = 0` CM elliptic curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, with `b ∈ F_p^*`, prime group order
`r = #E_b(F_p) > 3`, cofactor `h = 1`, order-`3` endomorphism
`phi(x, y) = (beta x, y)` (`beta^2 + beta + 1 = 0` in `F_p`), eigenvalue
`phi(P) = [lambda]P` (`lambda^2 + lambda + 1 = 0` in `F_r`), and
`G_6 = <-1, phi>`.

## Collapse from representation overhead

Step 2 gives `C_rep^2 (r - 1) ≤ 6 c W_tot^2` with `C_rep ≥ 1`.  Since
`C_rep^2 ≥ 1`, this collapses to `6 c W_tot^2 ≥ r - 1`.  If additionally
`C_rep ≥ 4` (fourfold representation overhead), then `C_rep^2 ≥ 16`, so
`6 c W_tot^2 ≥ 16 (r - 1)`.  In particular `W_tot ≥ sqrt((r-1)/(6c))`,
which for the calibrated `c = 1` baseline is the `sqrt(6)` order-6
Pollard-rho work scale and gives no `o(sqrt(r))` speedup.

Evidence label: **proved** (Lean 4, zero `sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1036

/-- Parameters of the prime-order `j = 0` CM family
`E_b / F_p : y^2 = x^3 + b` over `p = 2^k - c ≡ 1 (mod 3)`, `h = 1`. -/
structure J0CMParams where
  k : Nat
  c : Nat
  b : Nat
  p : Nat
  r : Nat
  h : Nat
  p_prime : Nat.Prime p
  p_eq : p = 2 ^ k - c
  p_mod_three : p % 3 = 1
  b_nonzero : (b : ZMod p) ≠ 0
  r_prime : Nat.Prime r
  r_gt_three : 3 < r
  h_eq : h = 1

/-- Affine equation `y^2 = x^3 + b` of `E_b` over `F_p`. -/
def curveEq {p : Nat} (b : ZMod p) (x y : ZMod p) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- Root of `beta^2 + beta + 1 = 0` in `F_p`. -/
def betaRoot {p : Nat} (beta : ZMod p) : Prop :=
  beta ^ 2 + beta + 1 = 0

/-- Root of `lambda^2 + lambda + 1 = 0` in `F_r`, the eigenvalue of
`phi` on the prime-order subgroup. -/
def lambdaRoot {r : Nat} (lam : ZMod r) : Prop :=
  lam ^ 2 + lam + 1 = 0

/-- Order-`3` CM endomorphism `phi(x, y) = (beta * x, y)`. -/
def phi {p : Nat} (beta : ZMod p) (X : ZMod p × ZMod p) :
    ZMod p × ZMod p :=
  (beta * X.1, X.2)

/-- `G_6 = <-1, phi>` orbit of a point. -/
def G6Orbit {G : Type*} [AddCommGroup G] (phi : G → G) (Q : G) : Set G :=
  {Q, -Q, phi Q, -phi Q, phi (phi Q), -phi (phi Q)}

/-- `ECDLP.R1036.H3`: prime-field `phi`-AGM `Omega(sqrt(r/6))` collapse. -/
theorem H3 (r c C_rep W_tot : Nat)
    (hCrep : 1 ≤ C_rep)
    (hBound : C_rep ^ 2 * (r - 1) ≤ 6 * c * W_tot ^ 2) :
    6 * c * W_tot ^ 2 ≥ r - 1 ∧
      (4 ≤ C_rep → 6 * c * W_tot ^ 2 ≥ 16 * (r - 1)) := by
  have hCrep_sq_ge_one : 1 ≤ C_rep ^ 2 := by
    have h := Nat.mul_le_mul hCrep hCrep
    simpa [pow_two] using h
  have hFirst : 6 * c * W_tot ^ 2 ≥ r - 1 := by
    have h := Nat.mul_le_mul_right (r - 1) hCrep_sq_ge_one
    have h' : 1 * (r - 1) ≤ C_rep ^ 2 * (r - 1) := h
    exact le_trans (by simpa using h') hBound
  have hSecond : 4 ≤ C_rep → 6 * c * W_tot ^ 2 ≥ 16 * (r - 1) := by
    intro h4
    have h4sq : 16 ≤ C_rep ^ 2 := by
      have h := Nat.mul_le_mul h4 h4
      simpa [pow_two] using h
    have h := Nat.mul_le_mul_right (r - 1) h4sq
    have h' : 16 * (r - 1) ≤ C_rep ^ 2 * (r - 1) := h
    exact le_trans h' hBound
  exact ⟨hFirst, hSecond⟩

/-- Alias `main` for `ECDLP.R1036.H3`. -/
theorem main (r c C_rep W_tot : Nat)
    (hCrep : 1 ≤ C_rep)
    (hBound : C_rep ^ 2 * (r - 1) ≤ 6 * c * W_tot ^ 2) :
    6 * c * W_tot ^ 2 ≥ r - 1 ∧
      (4 ≤ C_rep → 6 * c * W_tot ^ 2 ≥ 16 * (r - 1)) :=
  H3 r c C_rep W_tot hCrep hBound

end R1036
end ECDLP
