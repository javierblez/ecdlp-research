import Mathlib.Tactic

namespace ECDLP
namespace R1132

/-! # R1132 Step 2: Hasse-trace twist-order coupling and cofactor conservation (`ECDLP.R1132.H2`)

General short-Weierstrass setting (exact scope):
* $E/\mathbb{F}_p : y^2=x^3+ax+b$ ($p>3$, $4a^3+27b^2\not\equiv0\pmod p$)
  with Frobenius trace $t\in\mathbb{Z}$ and
  $|E(\mathbb{F}_p)| = p + 1 - t$.
* Its quadratic twist $E^d/\mathbb{F}_p : y^2=x^3+a d^2 x+b d^3$
  (for non-square $d\in\mathbb{F}_p^\times$) has
  $|E^d(\mathbb{F}_p)| = p + 1 + t$.
* Exact Hasse-trace coupling:
  $(p+1-t)+(p+1+t)=2p+2$.
* Twist-only oracle scope: when the twist oracle is bounded by twist cofactor
  $M_{\mathrm{crt}}\le h_t\le c$ (with $c\ge1$), residual work obeys
  $M_{\mathrm{crt}}W_{\mathrm{rem}}^2\ge r$, and total work satisfies
  $W_{\mathrm{tot}}\ge W_{\mathrm{rem}}$, then both satisfy the same bound
  with the uniform cofactor ceiling $c$:
  `c * W_rem ^ 2 >= r` and `c * W_tot ^ 2 >= r`.

Twist-secure curves are those with small twist cofactor $h_t\le c$; curves
with smooth twist orders ($h_t$ large) fall outside the small-$c$ regime.
-/

/-- Exact Hasse-trace twist-order coupling identity. -/
theorem H2_hasse_coupling (p t : Int) :
    (p + 1 - t) + (p + 1 + t) = 2 * p + 2 := by ring

/-- `ECDLP.R1132.H2`: Hasse-trace coupling and twist-cofactor conservation. -/
theorem H2 (p t : Int) (r M_crt h_t c W_rem W_tot : Nat)
    (_hc : c >= 1)
    (hM : M_crt <= h_t)
    (h_tc : h_t <= c)
    (h_rem : M_crt * W_rem ^ 2 >= r)
    (h_tot : W_tot >= W_rem) :
    ((p + 1 - t) + (p + 1 + t) = 2 * p + 2) ∧
      (c * W_rem ^ 2 >= r ∧ c * W_tot ^ 2 >= r) := by
  have hcouple : (p + 1 - t) + (p + 1 + t) = 2 * p + 2 := by ring
  have hMc : M_crt <= c := le_trans hM h_tc
  have hrem_big : M_crt * W_rem ^ 2 <= c * W_rem ^ 2 :=
    Nat.mul_le_mul_right (W_rem ^ 2) hMc
  have h1 : c * W_rem ^ 2 >= r := le_trans h_rem hrem_big
  have hsq : W_rem ^ 2 <= W_tot ^ 2 := Nat.pow_le_pow_left h_tot 2
  have hc_sq : c * W_rem ^ 2 <= c * W_tot ^ 2 :=
    Nat.mul_le_mul_left c hsq
  have h2 : c * W_tot ^ 2 >= r := le_trans h1 hc_sq
  exact ⟨hcouple, h1, h2⟩

/-- `main` alias for `H2`. -/
theorem main (p t : Int) (r M_crt h_t c W_rem W_tot : Nat)
    (hc : c >= 1)
    (hM : M_crt <= h_t)
    (h_tc : h_t <= c)
    (h_rem : M_crt * W_rem ^ 2 >= r)
    (h_tot : W_tot >= W_rem) :
    ((p + 1 - t) + (p + 1 + t) = 2 * p + 2) ∧
      (c * W_rem ^ 2 >= r ∧ c * W_tot ^ 2 >= r) :=
  H2 p t r M_crt h_t c W_rem W_tot hc hM h_tc h_rem h_tot

end R1132
end ECDLP
