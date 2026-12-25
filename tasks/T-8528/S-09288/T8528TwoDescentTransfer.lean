import Mathlib.Tactic

/-!
# T-8528 (ECDLP.R1028.H3): Vieta 2-descent square law and lossless transfer

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R1028`.  Proves:
1. the Vieta 2-descent identity `x1 * x2 * x3 = c^2` over fields (and its
   cleared-denominator CommRing form);
2. image-square identities `x(phi_hat(Q)) = (Y/(2X))^2`,
   `X(phi(P)) = (y/x)^2`, and the coset product `x * x(P+T) = B`;
3. lossless odd-order ECDLP transfer in any `AddCommGroup` from
   `phi_hat(phi(P)) = 2 • P` and `2*u ≡ 1 (mod r)`.
-/

namespace ECDLP.R1028

/-- Cleared-denominator Vieta 2-descent square-character identity over any
commutative ring:
`x1*x2*((y2-y1)^2 - (A+x1+x2)*(x2-x1)^2) = (y1*x2 - y2*x1)^2`. -/
theorem vieta2_cleared {R : Type*} [CommRing R]
    (A B x1 y1 x2 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + A * x1 ^ 2 + B * x1)
    (h2 : y2 ^ 2 = x2 ^ 3 + A * x2 ^ 2 + B * x2) :
    x1 * x2 * ((y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) =
      (y1 * x2 - y2 * x1) ^ 2 := by
  linear_combination (x2 - x1) * (x1 * h2 - x2 * h1)

/-- Field-level Vieta 2-descent identity: for distinct abscissae of two points
on `E_{A,B}`, with `m=(y2-y1)/(x2-x1)`, `c=y1-m*x1`, and
`x3=m^2-A-x1-x2`, one has `x1*x2*x3=c^2`. -/
theorem vieta2_field {K : Type*} [Field K]
    (A B x1 y1 x2 y2 : K)
    (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 + A * x1 ^ 2 + B * x1)
    (h2 : y2 ^ 2 = x2 ^ 3 + A * x2 ^ 2 + B * x2) :
    let m : K := (y2 - y1) / (x2 - x1)
    let c : K := y1 - m * x1
    let x3 : K := m ^ 2 - A - x1 - x2
    x1 * x2 * x3 = c ^ 2 := by
  intro m c x3
  have hdx : x2 - x1 ≠ 0 := by
    intro h
    exact hx (sub_eq_zero.mp h).symm
  have hclear := vieta2_cleared A B x1 y1 x2 y2 h1 h2
  have hm : y2 - y1 = m * (x2 - x1) := by
    dsimp only [m]
    field_simp [hdx]
  have hc : y1 * x2 - y2 * x1 = (x2 - x1) * c := by
    dsimp only [c]
    linear_combination (-x1) * hm
  have hcancel : (x2 - x1) ^ 2 *
      (x1 * x2 * (m ^ 2 - A - x1 - x2)) =
      (x2 - x1) ^ 2 * c ^ 2 := by
    have h := hclear
    rw [hm, hc] at h
    ring_nf at h ⊢
    exact h
  dsimp only [x3]
  exact mul_left_cancel₀ (pow_ne_zero 2 hdx) hcancel

/-- Image-square identity for the forward 2-isogeny abscissa:
`X(phi(x,y)) = y^2/x^2 = (y/x)^2`. -/
theorem phi_x_square {K : Type*} [Field K] (x y : K) :
    y ^ 2 / x ^ 2 = (y / x) ^ 2 := by
  rw [div_pow]

/-- Image-square identity for the dual 2-isogeny abscissa:
`x(phi_hat(X,Y)) = Y^2/(4X^2) = (Y/(2X))^2`. -/
theorem dual_x_square {K : Type*} [Field K] (X Y : K) :
    Y ^ 2 / (4 * X ^ 2) = (Y / (2 * X)) ^ 2 := by
  rw [div_pow]
  have hden : (2 * X) ^ 2 = 4 * X ^ 2 := by ring
  rw [hden]

/-- Coset-scaling identity for translation by `T=(0,0)`:
`x(P) * x(P+T) = x * (B/x) = B`. -/
theorem coset_x_product {K : Type*} [Field K]
    (B x : K) (hx : x ≠ 0) :
    x * (B / x) = B := by
  field_simp [hx]

/-- Field-level `ECDLP.R1028.H3` package combining Vieta 2-descent and the
image-square/coset identities. -/
theorem H3_field {K : Type*} [Field K]
    (A B x1 y1 x2 y2 X Y x : K)
    (hx12 : x1 ≠ x2) (hx : x ≠ 0)
    (h1 : y1 ^ 2 = x1 ^ 3 + A * x1 ^ 2 + B * x1)
    (h2 : y2 ^ 2 = x2 ^ 3 + A * x2 ^ 2 + B * x2) :
    (let m : K := (y2 - y1) / (x2 - x1)
     let c : K := y1 - m * x1
     let x3 : K := m ^ 2 - A - x1 - x2
     x1 * x2 * x3 = c ^ 2) ∧
    (y1 ^ 2 / x1 ^ 2 = (y1 / x1) ^ 2) ∧
    (Y ^ 2 / (4 * X ^ 2) = (Y / (2 * X)) ^ 2) ∧
    (x * (B / x) = B) := by
  refine ⟨?_, phi_x_square x1 y1, dual_x_square X Y, coset_x_product B x hx⟩
  exact vieta2_field A B x1 y1 x2 y2 hx12 h1 h2

/-- Lossless odd-order ECDLP transfer in any additive commutative group.
If `phi : G →+ H`, `phi_hat : H →+ G` satisfy
`phi_hat(phi(P)) = 2 • P`, `r` is odd, `2*u ≡ 1 (mod r)`, `r • G0 = 0`,
`r • Q = 0`, and `phi(Q) = k • phi(G0)`, then `Q = k • G0`. -/
theorem H3_group {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (phi : G →+ H) (phi_hat : H →+ G)
    (hcomp : ∀ P : G, phi_hat (phi P) = (2 : ℤ) • P)
    (r : ℤ) (_hr_odd : Odd r)
    (G0 Q : G) (k u : ℤ)
    (hG0r : r • G0 = 0) (hQr : r • Q = 0)
    (htrans : phi Q = k • phi G0)
    (hmod : (2 * u) ≡ 1 [ZMOD r]) :
    Q = k • G0 := by
  have hdvd : r ∣ (1 - 2 * u) := Int.modEq_iff_dvd.mp hmod
  rcases hdvd with ⟨t, ht⟩
  have h2u : 2 * u = 1 + r * (-t) := by linarith
  have hmap : phi_hat (phi Q) = k • phi_hat (phi G0) := by
    rw [htrans, map_zsmul]
  have h2raw : (2 : ℤ) • Q = k • ((2 : ℤ) • G0) := by
    rw [← hcomp Q, hmap, hcomp G0]
  have h2 : (2 : ℤ) • Q = (2 : ℤ) • (k • G0) := by
    calc
      (2 : ℤ) • Q = k • ((2 : ℤ) • G0) := h2raw
      _ = (k * 2) • G0 := by rw [smul_smul]
      _ = (2 * k) • G0 := by rw [mul_comm]
      _ = (2 : ℤ) • (k • G0) := by rw [smul_smul]
  have hu := congrArg (fun X : G => u • X) h2
  have hleft : u • ((2 : ℤ) • Q) = Q := by
    calc
      u • ((2 : ℤ) • Q) = (u * 2) • Q := by rw [smul_smul]
      _ = (2 * u) • Q := by rw [mul_comm]
      _ = (1 + r * (-t)) • Q := by rw [h2u]
      _ = (1 : ℤ) • Q + (r * (-t)) • Q := by rw [add_zsmul]
      _ = Q + ((-t) * r) • Q := by rw [one_zsmul, mul_comm]
      _ = Q + (-t) • (r • Q) := by rw [smul_smul]
      _ = Q + (-t) • (0 : G) := by rw [hQr]
      _ = Q := by simp
  have hright : u • ((2 : ℤ) • (k • G0)) = k • G0 := by
    calc
      u • ((2 : ℤ) • (k • G0)) = (u * 2) • (k • G0) := by rw [smul_smul]
      _ = (2 * u) • (k • G0) := by rw [mul_comm]
      _ = (1 + r * (-t)) • (k • G0) := by rw [h2u]
      _ = (1 : ℤ) • (k • G0) + (r * (-t)) • (k • G0) := by rw [add_zsmul]
      _ = k • G0 + ((-t) * r) • (k • G0) := by rw [one_zsmul, mul_comm]
      _ = k • G0 + (((-t) * r) * k) • G0 := by rw [smul_smul]
      _ = k • G0 + (((-t) * k) * r) • G0 := by
        rw [show ((-t) * r) * k = ((-t) * k) * r by ring]
      _ = k • G0 + ((-t) * k) • (r • G0) := by rw [← smul_smul]
      _ = k • G0 := by rw [hG0r]; simp
  exact hleft.symm.trans (hu.trans hright)

/-- Ring-level `ECDLP.R1028.H3` package (cleared-denominator Vieta law). -/
theorem H3 {R : Type*} [CommRing R]
    (A B x1 y1 x2 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + A * x1 ^ 2 + B * x1)
    (h2 : y2 ^ 2 = x2 ^ 3 + A * x2 ^ 2 + B * x2) :
    x1 * x2 * ((y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) =
      (y1 * x2 - y2 * x1) ^ 2 :=
  vieta2_cleared A B x1 y1 x2 y2 h1 h2

end ECDLP.R1028
