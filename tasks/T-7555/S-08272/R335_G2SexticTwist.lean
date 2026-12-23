import Mathlib.Tactic

namespace ECDLP.R335

/-- Sextic-twist coordinate map `(x,y) ↦ (d^2 x, d^3 y)`. -/
def twistX {R : Type*} [CommRing R] (d x : R) : R := d ^ 2 * x
def twistY {R : Type*} [CommRing R] (d y : R) : R := d ^ 3 * y

/-- Sextic-twist isomorphism: on `y^2 = x^3 + B`, the image satisfies
`(d^3 y)^2 = (d^2 x)^3 + d^6 B`. Choosing `B = b / d^6` maps the twist
`E': y^2 = x^3 + B` isomorphically onto `E: y^2 = x^3 + b`. -/
theorem sextic_twist_iso {F : Type*} [Field F] (d x y B : F)
    (hcurve : y ^ 2 = x ^ 3 + B) :
    (twistY d y) ^ 2 = (twistX d x) ^ 3 + d ^ 6 * B := by
  unfold twistX twistY
  calc
    (d ^ 3 * y) ^ 2 = d ^ 6 * y ^ 2 := by ring
    _ = d ^ 6 * (x ^ 3 + B) := by rw [hcurve]
    _ = (d ^ 2 * x) ^ 3 + d ^ 6 * B := by ring

/-- Frobenius order from the 12th cyclotomic factor: if
`r ∣ p^4 - p^2 + 1`, then `r ∣ p^6 + 1` and `r ∣ p^12 - 1`; in particular
Frobenius acts with order dividing 12 on the `r`-torsion (and `π^6 = -1`). -/
theorem phi12_implies_frob_order (p r : ℤ)
    (h : r ∣ p ^ 4 - p ^ 2 + 1) :
    r ∣ p ^ 12 - 1 ∧ r ∣ p ^ 6 + 1 := by
  rcases h with ⟨q, hq⟩
  constructor
  · refine ⟨(p ^ 6 - 1) * (p ^ 2 + 1) * q, ?_⟩
    linear_combination (p ^ 6 - 1) * (p ^ 2 + 1) * hq
  · refine ⟨(p ^ 2 + 1) * q, ?_⟩
    linear_combination (p ^ 2 + 1) * hq

/-- BLS12 Frobenius eigenvalue congruence: on BLS12 with
`r = z^4 - z^2 + 1`, `3p = (z-1)^2 r + 3z`, and a modular inverse witness
`r ∣ (3c - 1)`, one obtains directly `r ∣ (p - z)`, i.e. Frobenius acts as
`[z]` on the `r`-torsion. -/
theorem bls12_r_dvd_p_sub_z (z r p c : ℤ)
    (h3p : 3 * p = (z - 1) ^ 2 * r + 3 * z)
    (h3c : r ∣ (3 * c - 1)) :
    r ∣ (p - z) := by
  have h3 : 3 * (p - z) = (z - 1) ^ 2 * r := by
    linarith [h3p]
  rcases h3c with ⟨d, hd⟩
  refine ⟨c * (z - 1) ^ 2 - d * (p - z), ?_⟩
  calc
    p - z = c * (3 * (p - z)) - (3 * c - 1) * (p - z) := by ring
    _ = c * ((z - 1) ^ 2 * r) - (3 * c - 1) * (p - z) := by rw [h3]
    _ = c * ((z - 1) ^ 2 * r) - (r * d) * (p - z) := by rw [hd]
    _ = r * (c * (z - 1) ^ 2 - d * (p - z)) := by ring

/-- Named BLS12 Frobenius eigenvalue modular relation. -/
theorem bls12_frob_eigenvalue_mod (z r p c : ℤ)
    (_hr : r = z ^ 4 - z ^ 2 + 1)
    (h3p : 3 * p = (z - 1) ^ 2 * r + 3 * z)
    (h3c : r ∣ (3 * c - 1)) :
    r ∣ (p - z) :=
  bls12_r_dvd_p_sub_z z r p c h3p h3c

/-- 4D GLS congruence on the `r`-torsion: if `ψ` acts as `[z]` and
`z^4 - z^2 + 1 = 0`, then `ψ^4(Q) - ψ^2(Q) + Q = O` and
`ψ^2(Q) = [z^2]Q`. -/
theorem g2_gls4_congruence {R : Type*} [CommRing R] (z Q : R)
    (hr : z ^ 4 - z ^ 2 + 1 = 0) :
    (z ^ 4 * Q - z ^ 2 * Q + Q = 0) ∧
    (z * (z * Q) = z ^ 2 * Q) := by
  constructor
  · linear_combination Q * hr
  · ring

/-- Sixth Frobenius power relation on `G_2`: from `z^4 - z^2 + 1 = 0`,
`ψ^6(Q) = -Q`. -/
theorem g2_psi6_neg {R : Type*} [CommRing R] (z Q : R)
    (hr : z ^ 4 - z ^ 2 + 1 = 0) :
    z ^ 6 * Q = -Q := by
  have h6 : z ^ 6 = -1 := by
    linear_combination (z ^ 2 + 1) * hr
  rw [h6]
  ring

/-- Packaged `G_2` sextic-twist / GLS synthesis. -/
theorem main {F : Type*} [Field F] (d x y B : F)
    (hcurve : y ^ 2 = x ^ 3 + B)
    (p r z c : ℤ) (hphi : r ∣ p ^ 4 - p ^ 2 + 1)
    (h3p : 3 * p = (z - 1) ^ 2 * r + 3 * z)
    (h3c : r ∣ (3 * c - 1))
    (zF Q : F) (hrF : zF ^ 4 - zF ^ 2 + 1 = 0) :
    ((twistY d y) ^ 2 = (twistX d x) ^ 3 + d ^ 6 * B) ∧
    (r ∣ p ^ 12 - 1 ∧ r ∣ p ^ 6 + 1) ∧
    (r ∣ (p - z)) ∧
    (zF ^ 4 * Q - zF ^ 2 * Q + Q = 0) := by
  refine ⟨sextic_twist_iso d x y B hcurve,
    phi12_implies_frob_order p r hphi,
    bls12_r_dvd_p_sub_z z r p c h3p h3c, ?_⟩
  exact (g2_gls4_congruence (R := F) zF Q hrF).1

end ECDLP.R335
