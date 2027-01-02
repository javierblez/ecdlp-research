import Mathlib.Tactic

namespace ECDLP
namespace R1132

/-! # R1132 Step 1: Invalid-curve / quadratic-twist oracle CRT work conservation (`ECDLP.R1132.H1`)

General prime-field setting (exact family/model assumptions, evidence status:
proved algebraic work-conservation implication):
* $E/\mathbb{F}_p : y^2=x^3+ax+b$ ($p>3$, $4a^3+27b^2\not\equiv0\pmod p$)
  with prime-order subgroup $\langle P\rangle$ of order $r$.
* Invalid-curve or quadratic-twist oracle (Biehl--Meyer--Müller) leaks scalar
  residues modulo $M_{\mathrm{crt}}\ge1$ via $k\ge1$ queries, each costing
  $C_{\mathrm{ora}}\ge1$ field/group operations:
  `W_inv >= k * C_ora`.
* Residual scalar search space $R_{\mathrm{rem}}$ satisfies
  `M_crt * R_rem >= r`, with residual work `W_rem^2 >= R_rem`.
* Total work `W_tot >= W_inv + W_rem`.

`H1` proves `M_crt * W_rem^2 >= r` and
`M_crt * W_tot^2 >= M_crt * (k * C_ora)^2 + r`.
-/

/-- `ECDLP.R1132.H1`: invalid-curve / twist oracle CRT work conservation. -/
theorem H1 (r M_crt k C_ora W_inv R_rem W_rem W_tot : Nat)
    (_hM : M_crt >= 1)
    (_hk : k >= 1)
    (_hC : C_ora >= 1)
    (h_inv : W_inv >= k * C_ora)
    (h_cover : M_crt * R_rem >= r)
    (h_rem : W_rem ^ 2 >= R_rem)
    (h_tot : W_tot >= W_inv + W_rem) :
    M_crt * W_rem ^ 2 >= r ∧
      M_crt * W_tot ^ 2 >= M_crt * (k * C_ora) ^ 2 + r := by
  -- First conclusion: M_crt * W_rem^2 >= M_crt * R_rem >= r.
  have hMrem : M_crt * R_rem <= M_crt * W_rem ^ 2 :=
    Nat.mul_le_mul_left M_crt h_rem
  have hfirst : M_crt * W_rem ^ 2 >= r := le_trans h_cover hMrem
  -- Lower-bound total work by k*C_ora + W_rem >= a + b.
  have hsum1 : k * C_ora + W_rem <= W_inv + W_rem :=
    Nat.add_le_add_right h_inv W_rem
  have hsum2 : W_inv + W_rem <= W_tot := h_tot
  have hsum : k * C_ora + W_rem <= W_tot := le_trans hsum1 hsum2
  have hWsq : (k * C_ora + W_rem) ^ 2 <= W_tot ^ 2 :=
    Nat.pow_le_pow_left hsum 2
  -- Drop the nonnegative cross term in (a+b)^2.
  have hno_cross : (k * C_ora) ^ 2 + W_rem ^ 2 <=
      (k * C_ora + W_rem) ^ 2 := by
    have hEq : (k * C_ora + W_rem) ^ 2 =
        (k * C_ora) ^ 2 + W_rem ^ 2 + 2 * (k * C_ora) * W_rem := by ring
    rw [hEq]
    exact Nat.le_add_right _ _
  have hMno_cross : M_crt * ((k * C_ora) ^ 2 + W_rem ^ 2) <=
      M_crt * (k * C_ora + W_rem) ^ 2 :=
    Nat.mul_le_mul_left M_crt hno_cross
  have hMsum : M_crt * ((k * C_ora) ^ 2 + W_rem ^ 2) =
      M_crt * (k * C_ora) ^ 2 + M_crt * W_rem ^ 2 := by ring
  have hterm : M_crt * (k * C_ora) ^ 2 + r <=
      M_crt * ((k * C_ora) ^ 2 + W_rem ^ 2) := by
    rw [hMsum]
    exact Nat.add_le_add_left hfirst _
  have hMWsq : M_crt * (k * C_ora + W_rem) ^ 2 <=
      M_crt * W_tot ^ 2 :=
    Nat.mul_le_mul_left M_crt hWsq
  have hsecond : M_crt * (k * C_ora) ^ 2 + r <= M_crt * W_tot ^ 2 :=
    le_trans hterm (le_trans hMno_cross hMWsq)
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `H1`. -/
theorem main (r M_crt k C_ora W_inv R_rem W_rem W_tot : Nat)
    (hM : M_crt >= 1)
    (hk : k >= 1)
    (hC : C_ora >= 1)
    (h_inv : W_inv >= k * C_ora)
    (h_cover : M_crt * R_rem >= r)
    (h_rem : W_rem ^ 2 >= R_rem)
    (h_tot : W_tot >= W_inv + W_rem) :
    M_crt * W_rem ^ 2 >= r ∧
      M_crt * W_tot ^ 2 >= M_crt * (k * C_ora) ^ 2 + r :=
  H1 r M_crt k C_ora W_inv R_rem W_rem W_tot
    hM hk hC h_inv h_cover h_rem h_tot

end R1132
end ECDLP
