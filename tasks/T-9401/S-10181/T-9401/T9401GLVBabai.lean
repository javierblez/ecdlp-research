import Mathlib.Tactic

namespace ECDLP.GLVBabai

/-- Eisenstein CM Frobenius norm factorization over any commutative ring R:
if p = a^2 - a*b + b^2, t = 2*a - b, and r = p + 1 - t, then
r = (1 - a)^2 + (1 - a)*b + b^2. -/
theorem eisenstein_norm_factorization {R : Type*} [CommRing R] {p t r a b : R}
    (hp : p = a ^ 2 - a * b + b ^ 2) (ht : t = 2 * a - b) (hr : r = p + 1 - t) :
    r = (1 - a) ^ 2 + (1 - a) * b + b ^ 2 := by
  linear_combination hr + hp - ht

/-- Equivalent shifted form N(π - 1) = (a - 1)^2 - (a - 1)*b + b^2 over any CommRing R. -/
theorem eisenstein_norm_pi_sub_one {R : Type*} [CommRing R] {p t r a b : R}
    (hp : p = a ^ 2 - a * b + b ^ 2) (ht : t = 2 * a - b) (hr : r = p + 1 - t) :
    r = (a - 1) ^ 2 - (a - 1) * b + b ^ 2 := by
  linear_combination hr + hp - ht

/-- Cyclotomic GLV eigenvalue theorem in ZMod r:
whenever (r : ℤ) = (1 - a)^2 + (1 - a)*b + b^2, (b : ZMod r) * lam = ((1 - a : ℤ) : ZMod r),
and (b : ZMod r) is a unit in ZMod r, then lam^2 + lam + 1 = 0 and lam^3 = 1 in ZMod r. -/
theorem glv_eigenvalue_cyclotomic {r : ℕ} {a b : ℤ} {lam : ZMod r}
    (hr : (r : ℤ) = (1 - a) ^ 2 + (1 - a) * b + b ^ 2)
    (hlam : (b : ZMod r) * lam = ((1 - a : ℤ) : ZMod r))
    (hb : IsUnit (b : ZMod r)) :
    lam ^ 2 + lam + 1 = 0 ∧ lam ^ 3 = 1 := by
  have hnorm : ((1 - a : ℤ) : ZMod r) ^ 2 + ((1 - a : ℤ) : ZMod r) * (b : ZMod r) +
      (b : ZMod r) ^ 2 = 0 := by
    have hcast : (((1 - a) ^ 2 + (1 - a) * b + b ^ 2 : ℤ) : ZMod r) = ((r : ℤ) : ZMod r) := by
      rw [← hr]
    push_cast at hcast
    simpa using hcast
  have hmul : (b : ZMod r) ^ 2 * (lam ^ 2 + lam + 1) = 0 := by
    calc
      (b : ZMod r) ^ 2 * (lam ^ 2 + lam + 1)
          = ((b : ZMod r) * lam) ^ 2 + ((b : ZMod r) * lam) * (b : ZMod r) + (b : ZMod r) ^ 2 := by
            ring
      _ = ((1 - a : ℤ) : ZMod r) ^ 2 + ((1 - a : ℤ) : ZMod r) * (b : ZMod r) + (b : ZMod r) ^ 2 := by
            rw [hlam]
      _ = 0 := hnorm
  have hphi3 : lam ^ 2 + lam + 1 = 0 := (hb.pow 2).mul_right_eq_zero.mp hmul
  have hcube : lam ^ 3 = 1 := by
    linear_combination (lam - 1) * hphi3
  exact ⟨hphi3, hcube⟩

/-- Exact Cramer identity for 2D Babai GLV decomposition over any CommRing R:
if a1*b2 - b1*a2 = r, then r*(k - c1*a1 - c2*a2) = (b2*k - r*c1)*a1 + (-b1*k - r*c2)*a2
and r*(-c1*b1 - c2*b2) = (b2*k - r*c1)*b1 + (-b1*k - r*c2)*b2. -/
theorem babai_cramer_identities {R : Type*} [CommRing R] {r a1 b1 a2 b2 k c1 c2 : R}
    (hdet : a1 * b2 - b1 * a2 = r) :
    r * (k - c1 * a1 - c2 * a2) = (b2 * k - r * c1) * a1 + (-b1 * k - r * c2) * a2 ∧
    r * (-c1 * b1 - c2 * b2) = (b2 * k - r * c1) * b1 + (-b1 * k - r * c2) * b2 := by
  constructor
  · linear_combination -k * hdet
  · ring

/-- Exact modular reconstruction of the 2D GLV decomposition over ℤ:
if r ∣ (a1 + b1 * lam) and r ∣ (a2 + b2 * lam), then
r ∣ ((k - c1 * a1 - c2 * a2) + (-c1 * b1 - c2 * b2) * lam - k). -/
theorem babai_modular_reconstruction {r a1 b1 a2 b2 lam k c1 c2 : ℤ}
    (hv1 : r ∣ a1 + b1 * lam) (hv2 : r ∣ a2 + b2 * lam) :
    r ∣ (k - c1 * a1 - c2 * a2) + (-c1 * b1 - c2 * b2) * lam - k := by
  rcases hv1 with ⟨q1, hq1⟩
  rcases hv2 with ⟨q2, hq2⟩
  refine ⟨-(c1 * q1 + c2 * q2), ?_⟩
  linear_combination -c1 * hq1 - c2 * hq2

/-- Helper inequality: if r > 0, r * x = e1 * u1 + e2 * u2, 2 * |e1| ≤ r, and 2 * |e2| ≤ r,
then 2 * |x| ≤ |u1| + |u2|. -/
theorem babai_component_bound_aux {r x e1 e2 u1 u2 : ℤ}
    (hr : 0 < r) (heq : r * x = e1 * u1 + e2 * u2)
    (he1 : 2 * |e1| ≤ r) (he2 : 2 * |e2| ≤ r) :
    2 * |x| ≤ |u1| + |u2| := by
  have h1 : 2 * |r * x| = r * (2 * |x|) := by
    rw [abs_mul, abs_of_pos hr]
    ring
  have htri : |e1 * u1 + e2 * u2| ≤ |e1| * |u1| + |e2| * |u2| := by
    calc
      |e1 * u1 + e2 * u2| ≤ |e1 * u1| + |e2 * u2| := abs_add_le _ _
      _ = |e1| * |u1| + |e2| * |u2| := by rw [abs_mul, abs_mul]
  have hprod : r * (2 * |x|) ≤ r * (|u1| + |u2|) := by
    have hu1 : 0 ≤ |u1| := abs_nonneg u1
    have hu2 : 0 ≤ |u2| := abs_nonneg u2
    have hmul1 : (2 * |e1|) * |u1| ≤ r * |u1| := mul_le_mul_of_nonneg_right he1 hu1
    have hmul2 : (2 * |e2|) * |u2| ≤ r * |u2| := mul_le_mul_of_nonneg_right he2 hu2
    calc
      r * (2 * |x|) = 2 * |r * x| := h1.symm
      _ = 2 * |e1 * u1 + e2 * u2| := by rw [heq]
      _ ≤ 2 * (|e1| * |u1| + |e2| * |u2|) := by linarith
      _ = (2 * |e1|) * |u1| + (2 * |e2|) * |u2| := by ring
      _ ≤ r * |u1| + r * |u2| := add_le_add hmul1 hmul2
      _ = r * (|u1| + |u2|) := by ring
  nlinarith

/-- Exact 2D Babai nearest-plane GLV decomposition theorem over ℤ:
given basis (a1, b1), (a2, b2) of L_lam with determinant a1*b2 - b1*a2 = r (r > 0) and
rounded integers c1, c2 satisfying 2*|r*c1 - b2*k| ≤ r and 2*|r*c2 + b1*k| ≤ r,
the residual (k1, k2) = (k - c1*a1 - c2*a2, -c1*b1 - c2*b2) satisfies exact modular
reconstruction and sharp component bounds 2*|k1| ≤ |a1| + |a2| and 2*|k2| ≤ |b1| + |b2|. -/
theorem babai_glv_decomposition {r a1 b1 a2 b2 lam k c1 c2 : ℤ}
    (hr : 0 < r) (hdet : a1 * b2 - b1 * a2 = r)
    (hv1 : r ∣ a1 + b1 * lam) (hv2 : r ∣ a2 + b2 * lam)
    (hc1 : 2 * |r * c1 - b2 * k| ≤ r) (hc2 : 2 * |r * c2 + b1 * k| ≤ r) :
    let k1 := k - c1 * a1 - c2 * a2
    let k2 := -c1 * b1 - c2 * b2
    r ∣ k1 + k2 * lam - k ∧ 2 * |k1| ≤ |a1| + |a2| ∧ 2 * |k2| ≤ |b1| + |b2| := by
  dsimp only
  have hcram := babai_cramer_identities (k := k) (c1 := c1) (c2 := c2) hdet
  have he1 : 2 * |b2 * k - r * c1| ≤ r := by
    have : |b2 * k - r * c1| = |r * c1 - b2 * k| := abs_sub_comm _ _
    rw [this]
    exact hc1
  have he2 : 2 * |-b1 * k - r * c2| ≤ r := by
    have : |-b1 * k - r * c2| = |r * c2 + b1 * k| := by
      rw [show -b1 * k - r * c2 = -(r * c2 + b1 * k) by ring, abs_neg]
    rw [this]
    exact hc2
  exact ⟨babai_modular_reconstruction hv1 hv2,
         babai_component_bound_aux hr hcram.1 he1 he2,
         babai_component_bound_aux hr hcram.2 he1 he2⟩

/-- Euclidean L2 norm consequence of the Babai component bounds:
4 * (k1^2 + k2^2) ≤ 2 * (a1^2 + b1^2 + a2^2 + b2^2). -/
theorem babai_l2_norm_bound {k1 k2 a1 b1 a2 b2 : ℤ}
    (hk1 : 2 * |k1| ≤ |a1| + |a2|) (hk2 : 2 * |k2| ≤ |b1| + |b2|) :
    4 * (k1 ^ 2 + k2 ^ 2) ≤ 2 * (a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2) := by
  have h1 : (2 * |k1|) ^ 2 ≤ (|a1| + |a2|) ^ 2 := by
    nlinarith [abs_nonneg k1, abs_nonneg a1, abs_nonneg a2]
  have h2 : (2 * |k2|) ^ 2 ≤ (|b1| + |b2|) ^ 2 := by
    nlinarith [abs_nonneg k2, abs_nonneg b1, abs_nonneg b2]
  have hsq1 : |k1| ^ 2 = k1 ^ 2 := sq_abs k1
  have hsq2 : |k2| ^ 2 = k2 ^ 2 := sq_abs k2
  have ha1 : |a1| ^ 2 = a1 ^ 2 := sq_abs a1
  have ha2 : |a2| ^ 2 = a2 ^ 2 := sq_abs a2
  have hb1 : |b1| ^ 2 = b1 ^ 2 := sq_abs b1
  have hb2 : |b2| ^ 2 = b2 ^ 2 := sq_abs b2
  nlinarith [sq_nonneg (|a1| - |a2|), sq_nonneg (|b1| - |b2|)]

/-- Existence of exact integer rounding witness: for every r > 0 and x : ℤ,
there exists c : ℤ with 2 * |r * c - x| ≤ r. -/
theorem exists_nearest_int {r : ℤ} (hr : 0 < r) (x : ℤ) :
    ∃ c : ℤ, 2 * |r * c - x| ≤ r := by
  refine ⟨(2 * x + r) / (2 * r), ?_⟩
  have h2r : 0 < 2 * r := by omega
  have hdm : (2 * r) * ((2 * x + r) / (2 * r)) + (2 * x + r) % (2 * r) = 2 * x + r :=
    Int.mul_ediv_add_emod (2 * x + r) (2 * r)
  have hlo := Int.emod_nonneg (2 * x + r) (ne_of_gt h2r)
  have hhi := Int.emod_lt_of_pos (2 * x + r) h2r
  set q := (2 * x + r) / (2 * r)
  set rem := (2 * x + r) % (2 * r)
  have hdiff : 2 * (r * q - x) = r - rem := by linarith
  have hle : |r - rem| ≤ r := by
    rw [abs_le]
    omega
  calc
    2 * |r * q - x| = |2 * (r * q - x)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    _ = |r - rem| := by rw [hdiff]
    _ ≤ r := hle

/-- Group-level GLV scalar-multiplication correctness in any [AddCommGroup E]:
if phi : E →+ E satisfies phi P = lam • P and r • P = 0, then
k1 • P + k2 • phi P = k • P whenever r ∣ (k1 + k2 * lam - k). -/
theorem glv_group_reconstruction {E : Type*} [AddCommGroup E] (P : E) (phi : E →+ E)
    {r lam k k1 k2 : ℤ}
    (hphi : phi P = lam • P) (hord : r • P = 0)
    (hcong : r ∣ k1 + k2 * lam - k) :
    k1 • P + k2 • phi P = k • P := by
  rcases hcong with ⟨q, hq⟩
  have hsum : k1 + k2 * lam = k + q * r := by linarith
  calc
    k1 • P + k2 • phi P = k1 • P + k2 • (lam • P) := by rw [hphi]
    _ = k1 • P + (k2 * lam) • P := by rw [mul_zsmul]
    _ = (k1 + k2 * lam) • P := (add_zsmul P k1 (k2 * lam)).symm
    _ = (k + q * r) • P := by rw [hsum]
    _ = k • P + (q * r) • P := add_zsmul P k (q * r)
    _ = k • P + q • (r • P) := by rw [mul_zsmul]
    _ = k • P + q • (0 : E) := by rw [hord]
    _ = k • P := by simp

/-- Full end-to-end GLV Babai decomposition & group-level reconstruction theorem:
for every scalar k : ℤ, there exist bounded (k1, k2) with 2*|k1| ≤ |a1| + |a2|,
2*|k2| ≤ |b1| + |b2|, and k1 • P + k2 • phi P = k • P. -/
theorem glv_full_existence_and_correctness {E : Type*} [AddCommGroup E] (P : E) (phi : E →+ E)
    {r a1 b1 a2 b2 lam : ℤ}
    (hr : 0 < r) (hdet : a1 * b2 - b1 * a2 = r)
    (hv1 : r ∣ a1 + b1 * lam) (hv2 : r ∣ a2 + b2 * lam)
    (hphi : phi P = lam • P) (hord : r • P = 0) (k : ℤ) :
    ∃ k1 k2 : ℤ,
      2 * |k1| ≤ |a1| + |a2| ∧
      2 * |k2| ≤ |b1| + |b2| ∧
      k1 • P + k2 • phi P = k • P := by
  rcases exists_nearest_int hr (b2 * k) with ⟨c1, hc1⟩
  rcases exists_nearest_int hr (-b1 * k) with ⟨c2, hc2⟩
  have hc2' : 2 * |r * c2 + b1 * k| ≤ r := by
    have : r * c2 + b1 * k = r * c2 - -b1 * k := by ring
    rw [this]
    exact hc2
  have hdec := babai_glv_decomposition hr hdet hv1 hv2 hc1 hc2'
  refine ⟨k - c1 * a1 - c2 * a2, -c1 * b1 - c2 * b2, hdec.2.1, hdec.2.2, ?_⟩
  exact glv_group_reconstruction P phi hphi hord hdec.1

/-- Group-level G_6 endomorphism polynomial relations: if phi P = lam • P, r • P = 0,
and r ∣ (lam^2 + lam + 1), then phi(phi P) + phi P + P = 0 and phi(phi(phi P)) = P. -/
theorem glv_endo_order_three {E : Type*} [AddCommGroup E] (P : E) (phi : E →+ E)
    {r lam : ℤ} (hphi : phi P = lam • P) (hord : r • P = 0)
    (hphi3 : r ∣ lam ^ 2 + lam + 1) :
    phi (phi P) + phi P + P = 0 ∧ phi (phi (phi P)) = P := by
  have hphi2 : phi (phi P) = (lam ^ 2) • P := by
    rw [hphi, map_zsmul, hphi, ← mul_zsmul]
    congr 1
    ring
  have hphi3_pt : phi (phi (phi P)) = (lam ^ 3) • P := by
    rw [hphi2, map_zsmul, hphi, ← mul_zsmul]
    congr 1
    ring
  rcases hphi3 with ⟨q, hq⟩
  have hsum0 : phi (phi P) + phi P + P = 0 := by
    calc
      phi (phi P) + phi P + P = (lam ^ 2) • P + lam • P + (1 : ℤ) • P := by
        rw [hphi2, hphi, one_zsmul]
      _ = (lam ^ 2 + lam + 1) • P := by
        rw [← add_zsmul, ← add_zsmul]
      _ = (r * q) • P := by rw [hq]
      _ = (q * r) • P := by rw [mul_comm]
      _ = q • (r • P) := mul_zsmul P q r
      _ = 0 := by rw [hord, smul_zero]
  have hcube : phi (phi (phi P)) = P := by
    have hcube_z : lam ^ 3 = 1 + (q * (lam - 1)) * r := by
      linear_combination (lam - 1) * hq
    calc
      phi (phi (phi P)) = (lam ^ 3) • P := hphi3_pt
      _ = (1 + (q * (lam - 1)) * r) • P := by rw [hcube_z]
      _ = (1 : ℤ) • P + ((q * (lam - 1)) * r) • P := add_zsmul P _ _
      _ = P + (q * (lam - 1)) • (r • P) := by rw [one_zsmul, mul_zsmul]
      _ = P := by rw [hord, smul_zero, add_zero]
  exact ⟨hsum0, hcube⟩

end ECDLP.GLVBabai
