import Mathlib.Tactic

namespace ECDLP
namespace R1133

/-! # R1133 Step 2: Frobenius-discriminant endomorphism-degree conservation (`ECDLP.R1133.H2`)

Ordinary prime-field elliptic-curve setting (exact scope, evidence status:
proved elementary integer identities/lower bounds):
* $E/\mathbb{F}_p : y^2=x^3+ax+b$ over a prime $p>3$ with discriminant
  nonzero, Frobenius trace $t\in\mathbb{Z}$ satisfying the Hasse bound
  $t^2\le4p$, and Frobenius discriminant $D_\pi=4p-t^2$.
* A non-scalar endomorphism $\phi=u+v\pi\in\mathbb{Z}[\pi]$
  ($u,v\in\mathbb{Z}$, $v\ne0$) has degree
  \[
    \deg(\phi)=u^2+u v t+v^2p.
  \]
* Exact quadratic-form identity:
  \[
    4(u^2+uvt+v^2p)=(2u+vt)^2+v^2(4p-t^2).
  \]
* Whenever $4p-t^2\ge D_{\min}\ge0$, this enforces
  \[
    4\deg(\phi)\ge4p-t^2\ge D_{\min}.
  \]
-/

/-- `ECDLP.R1133.H2`: Frobenius-discriminant endomorphism-degree identity and
lower bounds. -/
theorem H2 (p t u v D_min : Int)
    (hHasse : t ^ 2 <= 4 * p)
    (_hDmin : 0 <= D_min)
    (hDle : D_min <= 4 * p - t ^ 2)
    (hv : v ≠ 0) :
    4 * (u ^ 2 + u * v * t + v ^ 2 * p) =
        (2 * u + v * t) ^ 2 + v ^ 2 * (4 * p - t ^ 2) ∧
      4 * (u ^ 2 + u * v * t + v ^ 2 * p) >= 4 * p - t ^ 2 ∧
      4 * (u ^ 2 + u * v * t + v ^ 2 * p) >= D_min := by
  have hid : 4 * (u ^ 2 + u * v * t + v ^ 2 * p) =
      (2 * u + v * t) ^ 2 + v ^ 2 * (4 * p - t ^ 2) := by ring
  have hd_nonneg : 0 <= 4 * p - t ^ 2 := by linarith
  have hsq_nonneg : 0 <= (2 * u + v * t) ^ 2 := sq_nonneg _
  have hv2 : 1 <= v ^ 2 := by
    have hpos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
    omega
  have hv2d : 4 * p - t ^ 2 <= v ^ 2 * (4 * p - t ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hv2 hd_nonneg
    simpa using h
  have hge : 4 * p - t ^ 2 <=
      (2 * u + v * t) ^ 2 + v ^ 2 * (4 * p - t ^ 2) := by
    have h := add_le_add hsq_nonneg hv2d
    simpa using h
  have hfirst : 4 * (u ^ 2 + u * v * t + v ^ 2 * p) >= 4 * p - t ^ 2 := by
    rw [hid]
    exact hge
  have hsecond : 4 * (u ^ 2 + u * v * t + v ^ 2 * p) >= D_min :=
    le_trans hDle hfirst
  exact ⟨hid, hfirst, hsecond⟩

/-- `main` alias for `H2`. -/
theorem main (p t u v D_min : Int)
    (hHasse : t ^ 2 <= 4 * p)
    (hDmin : 0 <= D_min)
    (hDle : D_min <= 4 * p - t ^ 2)
    (hv : v ≠ 0) :
    4 * (u ^ 2 + u * v * t + v ^ 2 * p) =
        (2 * u + v * t) ^ 2 + v ^ 2 * (4 * p - t ^ 2) ∧
      4 * (u ^ 2 + u * v * t + v ^ 2 * p) >= 4 * p - t ^ 2 ∧
      4 * (u ^ 2 + u * v * t + v ^ 2 * p) >= D_min :=
  H2 p t u v D_min hHasse hDmin hDle hv

end R1133
end ECDLP
