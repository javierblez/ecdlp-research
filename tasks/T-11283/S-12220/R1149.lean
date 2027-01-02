import Mathlib.Tactic

/-!
# R1149 Step 1: Cofactor-Projection and CRT Subgroup-Order Invariance
(`ECDLP.R1149.H1`)

Target setting: general prime-field elliptic curves
`E/F_p : y^2 = x^3 + a x + b` (`p > 3`, `4a^3 + 27b^2 ≠ 0 mod p`) with full
group order `N = h * r`, prime subgroup order `r`, and target `Q = [n]P` in
`<P>`.  Given an estimate `n_r` congruent to `n` modulo `r` and a cofactor
`h` with inverse factor `u` (`r ∣ u*h - 1`), the CRT lift
`n_crt = n_r * (u*h) + n_h * (v*r)` keeps the right residue modulo `r`.
The theorem is pure integer divisibility and holds for every modulus `r`
and every integer cofactor/CRT data.

Evidence status: **proved** algebraic invariance (Lean 4, zero `sorry`,
standard axioms only).  No ECDLP security, hardness, or complexity claim.
-/

namespace ECDLP
namespace R1149

/-- `ECDLP.R1149.H1`: cofactor projection `n_r * (u*h)` and CRT lift
`n_r*(u*h) + n_h*(v*r)` are both congruent to `n` modulo `r`. -/
theorem H1 (r h u v n n_r n_h : Int)
    (h1 : r ∣ n_r - n)
    (h2 : r ∣ u * h - 1) :
    r ∣ n_r * (u * h) - n ∧
      r ∣ n_r * (u * h) + n_h * (v * r) - n := by
  have h3 : r ∣ n_r * (u * h) - n := by
    have hid : n_r * (u * h) - n =
        (n_r - n) * (u * h) + n * (u * h - 1) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left h1 (u * h))
      (dvd_mul_of_dvd_right h2 n)
  refine ⟨h3, ?_⟩
  have hcrt : r ∣ n_h * (v * r) := by
    have hid : n_h * (v * r) = r * (n_h * v) := by ring
    rw [hid]
    exact dvd_mul_right r (n_h * v)
  have hid2 : n_r * (u * h) + n_h * (v * r) - n =
      (n_r * (u * h) - n) + n_h * (v * r) := by ring
  rw [hid2]
  exact dvd_add h3 hcrt

/-- Alias `main` for `ECDLP.R1149.H1`. -/
theorem main (r h u v n n_r n_h : Int)
    (h1 : r ∣ n_r - n)
    (h2 : r ∣ u * h - 1) :
    r ∣ n_r * (u * h) - n ∧
      r ∣ n_r * (u * h) + n_h * (v * r) - n :=
  H1 r h u v n n_r n_h h1 h2

end R1149
end ECDLP
