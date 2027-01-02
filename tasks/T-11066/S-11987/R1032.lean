import Mathlib.Tactic

namespace ECDLP
namespace R1032

/-! # R1032 Step 2: $G_6$-quotient Co-$Z$ field-multiplication conservation (`ECDLP.R1032.H2`)

Family and model parameters (evidence status: conditional algebraic
work-conservation theorem, proved in the Lean 4 kernel):
* $E_b/\mathbb{F}_p : y^2=x^3+b$ ($a=0$, $b\in\mathbb{F}_p^*$) over
  pseudo-Mersenne $p=2^k-c \equiv 1\pmod3$, prime order
  $r=\#E_b(\mathbb{F}_p)>3$, cofactor $h=1$, and $G_6=\langle-1,\phi\rangle$
  acting freely on the $r-1$ non-identity points (so $N_6=(r-1)/6$ orbits).
* $G_6$-quotient collision lower bound `r - 1 <= 6 * c * W_step ^ 2`.
* Meloni Co-$Z$ `ZADDU` prime-field operation cost is $5\mathbf{M}+2\mathbf{S}$;
  we model the multiplication cost per walk step by `M_coz >= 5`.
* Total field-multiplication work `W_mul >= M_coz * W_step`.

`H2` proves `M_coz ^ 2 * (r - 1) <= 6 * c * W_mul ^ 2` and
`25 * (r - 1) <= 6 * c * W_mul ^ 2`, conserving the work floor against the
calibrated $\sqrt{6}$ order-$6$ Pollard-rho baseline.
-/

/-- `ECDLP.R1032.H2`: $G_6$-quotient Co-$Z$ field-multiplication
conservation. -/
theorem H2 (r c W_step M_coz W_mul : Nat)
    (h_base : r - 1 <= 6 * c * W_step ^ 2)
    (hM : M_coz >= 5)
    (h_mul : W_mul >= M_coz * W_step) :
    M_coz ^ 2 * (r - 1) <= 6 * c * W_mul ^ 2 ∧
      25 * (r - 1) <= 6 * c * W_mul ^ 2 := by
  -- M_coz^2 >= 25 from M_coz >= 5.
  have h5sq : 5 ^ 2 <= M_coz ^ 2 := Nat.pow_le_pow_left hM 2
  have h25 : 25 <= M_coz ^ 2 := by simpa using h5sq
  -- Squaring the multiplication-work hypothesis.
  have hprod_sq : (M_coz * W_step) ^ 2 <= W_mul ^ 2 :=
    Nat.pow_le_pow_left h_mul 2
  have hstep_mul : 6 * c * (M_coz * W_step) ^ 2 <= 6 * c * W_mul ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hprod_sq
  -- First conclusion: multiply baseline by M_coz^2.
  have hmul : M_coz ^ 2 * (r - 1) <= M_coz ^ 2 * (6 * c * W_step ^ 2) :=
    Nat.mul_le_mul_left (M_coz ^ 2) h_base
  have hterm : M_coz ^ 2 * (6 * c * W_step ^ 2) <= 6 * c * W_mul ^ 2 := by
    have hEq : M_coz ^ 2 * (6 * c * W_step ^ 2) =
        6 * c * (M_coz * W_step) ^ 2 := by ring
    rw [hEq]
    exact hstep_mul
  have hfirst : M_coz ^ 2 * (r - 1) <= 6 * c * W_mul ^ 2 :=
    le_trans hmul hterm
  -- Second conclusion: 25 <= M_coz^2.
  have h25mul : 25 * (r - 1) <= M_coz ^ 2 * (r - 1) :=
    Nat.mul_le_mul_right (r - 1) h25
  exact ⟨hfirst, le_trans h25mul hfirst⟩

/-- `main` alias for `H2`. -/
theorem main (r c W_step M_coz W_mul : Nat)
    (h_base : r - 1 <= 6 * c * W_step ^ 2)
    (hM : M_coz >= 5)
    (h_mul : W_mul >= M_coz * W_step) :
    M_coz ^ 2 * (r - 1) <= 6 * c * W_mul ^ 2 ∧
      25 * (r - 1) <= 6 * c * W_mul ^ 2 :=
  H2 r c W_step M_coz W_mul h_base hM h_mul

end R1032
end ECDLP
