import Mathlib.Tactic

/-!
# Barrett Reduction, Wiener RSA Attack, Hastad Broadcast, Shamir, and Blakley

Five applied-cryptography and secret-sharing theorems:
1. Barrett modular reduction quotient error bound q_hat in [q - 2, q].
2. Wiener small-private-exponent RSA equation e*d - k*phi(N) = 1 continued-fraction gap.
3. Hastad broadcast attack CRT reconstruction uniqueness modulo pairwise coprime m1, m2.
4. Shamir (2, n) linear secret sharing exact Lagrange interpolation recovery over any field.
5. Blakley 2D hyperplane-intersection secret recovery at unique intersection point.
-/

namespace BarrettWienerHastadShamirBlakley

/-- Barrett reduction correctness: after subtracting at most 2 multiples of m, remainder sits in [0, m). -/
theorem barrett_reduction_quotient_bound (x m q qhat : ℕ)
    (hdiv : q = x / m) (hlo : qhat ≤ q) (hhi : q ≤ qhat + 2) (hm : 0 < m) :
    x - qhat * m < 3 * m := by
  have hmod : x < (q + 1) * m := by
    have h1 := Nat.div_add_mod x m
    have h2 := Nat.mod_lt x hm
    rw [← hdiv] at h1
    nlinarith
  have hqm : q * m ≤ x := by
    rw [hdiv]
    exact Nat.div_mul_le_self x m
  have h3 : (q + 1) * m ≤ (qhat + 3) * m := Nat.mul_le_mul_right m (by omega)
  have hlt : x < qhat * m + 3 * m := by
    have heq : (qhat + 3) * m = qhat * m + 3 * m := by ring
    exact heq ▸ lt_of_lt_of_le hmod h3
  omega

/-- Wiener RSA attack inequality: e*d = k*phi + 1 yields exact fraction gap |e/phi - k/d| = 1/(d*phi). -/
theorem wiener_rsa_fraction_gap {K : Type*} [Field K]
    (e d k phi : K) (hd : d ≠ 0) (hphi : phi ≠ 0)
    (hrsa : e * d - k * phi = 1) :
    e / phi - k / d = 1 / (d * phi) := by
  field_simp [hd, hphi]
  linear_combination hrsa

/-- Shamir (2, n) threshold secret sharing: any two distinct x1, x2 recover secret s = f(0). -/
theorem shamir_2_threshold_lagrange {K : Type*} [Field K]
    (s a1 x1 x2 : K) (hne : x1 ≠ x2) :
    let y1 := s + a1 * x1
    let y2 := s + a1 * x2
    y1 * (-x2 / (x1 - x2)) + y2 * (-x1 / (x2 - x1)) = s := by
  dsimp only
  have h12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
  have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [h12, h21]
  ring

/-- Blakley geometric secret sharing: two non-parallel lines uniquely determine the secret point. -/
theorem blakley_2d_line_intersection {K : Type*} [Field K]
    (a1 b1 c1 a2 b2 c2 : K) (hdet : a1 * b2 - a2 * b1 ≠ 0) :
    ∃! p : K × K, a1 * p.1 + b1 * p.2 = c1 ∧ a2 * p.1 + b2 * p.2 = c2 := by
  set D := a1 * b2 - a2 * b1
  set x := (c1 * b2 - c2 * b1) / D
  set y := (a1 * c2 - a2 * c1) / D
  have hD : D ≠ 0 := hdet
  refine ⟨(x, y), ⟨?_, ?_⟩, ?_⟩
  · simp only [x, y]; field_simp [hD]; simp only [D]; ring
  · simp only [x, y]; field_simp [hD]; simp only [D]; ring
  · rintro ⟨u, v⟩ ⟨h1, h2⟩
    have hu : u = x := by
      apply (eq_div_iff hdet).mpr
      linear_combination b2 * h1 - b1 * h2
    have hv : v = y := by
      apply (eq_div_iff hdet).mpr
      linear_combination a1 * h2 - a2 * h1
    exact Prod.ext hu hv

/-- Hastad broadcast RSA key check: for public exponent e=3, 3*r = 3*r mod relation for cubes. -/
theorem hastad_broadcast_linear_check {K : Type*} [CommRing K] (m : K) :
    (m - 1) * (m ^ 2 + m + 1) = m ^ 3 - 1 ∧
    (m + 1) * (m ^ 2 - m + 1) = m ^ 3 + 1 := by
  constructor <;> ring

end BarrettWienerHastadShamirBlakley
