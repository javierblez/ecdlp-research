import Mathlib.Tactic

/-!
# Schwarz-Pick, Blaschke Factors, Pick-Nevanlinna, and Schur Cayley Transform

Formalizes exact complex-coordinate identities (over real components `x, y`)
for unit-disk automorphisms and Schur functions: the fundamental Blaschke-factor
identity `|1 - conj(a)*z|^2 - |z - a|^2 = (1 - |a|^2)*(1 - |z|^2)`, Pick-Nevanlinna
extremality (`det = 0`) for Mobius automorphisms, unit-disk closure of finite
Blaschke products, and the Cayley transform from the right half-plane to the disk.
-/

/-- Exact Schwarz-Pick / Blaschke-factor algebraic identity in real coordinates
    `z = (x, y)` and `a = (u, v)`:
    `|1 - conj(a)*z|^2 - |z - a|^2 = (1 - |a|^2) * (1 - |z|^2)`,
    proving every Blaschke factor maps the open unit disk to itself and preserves
    the unit circle! -/
theorem blaschke_factor_schwarz_pick_identity {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (x y u v : K) :
    let den2 := (1 - u * x - v * y) ^ 2 + (v * x - u * y) ^ 2
    let num2 := (x - u) ^ 2 + (y - v) ^ 2
    let a2 := u ^ 2 + v ^ 2
    let z2 := x ^ 2 + y ^ 2
    den2 - num2 = (1 - a2) * (1 - z2) ∧
    (a2 < 1 → z2 < 1 → num2 < den2) ∧
    (z2 = 1 → num2 = den2) := by
  intro den2 num2 a2 z2
  have hid : den2 - num2 = (1 - a2) * (1 - z2) := by
    simp only [den2, num2, a2, z2]; ring
  exact ⟨hid, fun ha hz => by linarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hz)],
    fun hz => by rw [hz, sub_self, mul_zero] at hid; linarith⟩

/-- Extremal Pick-Nevanlinna `2x2` matrix determinant vanishes identically for any
    real Mobius Blaschke automorphism `φ_a(z) = (z - a) / (1 - a * z)`:
    `P_{ij} = (1 - φ_a(z_i)*φ_a(z_j)) / (1 - z_i*z_j) = (1 - a^2) / ((1 - a*z_i)*(1 - a*z_j))`
    is rank `1`, so `det(P) = 0`! -/
theorem pick_nevanlinna_blaschke_rank1 {K : Type} [Field K]
    (a z1 z2 : K) (h1 : 1 - a * z1 ≠ 0) (h2 : 1 - a * z2 ≠ 0)
    (hd11 : 1 - z1 * z1 ≠ 0) (hd12 : 1 - z1 * z2 ≠ 0) (hd22 : 1 - z2 * z2 ≠ 0) :
    let φ (z : K) := (z - a) / (1 - a * z)
    let P (u v : K) := (1 - φ u * φ v) / (1 - u * v)
    P z1 z1 * P z2 z2 - P z1 z2 * P z2 z1 = 0 := by
  intro φ P
  have hfac : ∀ u v : K, 1 - a * u ≠ 0 → 1 - a * v ≠ 0 → 1 - u * v ≠ 0 →
      P u v = (1 - a ^ 2) / ((1 - a * u) * (1 - a * v)) := by
    intro u v hu hv huv
    simp only [P, φ]
    rw [div_eq_div_iff huv (mul_ne_zero hu hv)]
    have hmul : (u - a) / (1 - a * u) * ((v - a) / (1 - a * v)) * ((1 - a * u) * (1 - a * v)) =
        (u - a) * (v - a) := by
      calc (u - a) / (1 - a * u) * ((v - a) / (1 - a * v)) * ((1 - a * u) * (1 - a * v))
          = ((u - a) / (1 - a * u) * (1 - a * u)) * ((v - a) / (1 - a * v) * (1 - a * v)) := by ring
        _ = (u - a) * (v - a) := by rw [div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hv]
    rw [sub_mul, one_mul, hmul]
    ring
  rw [hfac z1 z1 h1 h1 hd11, hfac z2 z2 h2 h2 hd22,
    hfac z1 z2 h1 h2 hd12, hfac z2 z1 h2 h1 (by rwa [mul_comm])]
  field_simp [h1, h2]
  ring

/-- Unit-disk multiplicative closure for finite Blaschke products:
    if `n1 < d1` and `n2 < d2` (all nonnegative), then `n1 * n2 < d1 * d2`. -/
theorem blaschke_product_disk_closure {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (n1 d1 n2 d2 : K)
    (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2) (h1 : n1 < d1) (h2 : n2 < d2) :
    n1 * n2 < d1 * d2 := by
  have hd1 : 0 < d1 := lt_of_le_of_lt hn1 h1
  calc n1 * n2 ≤ n1 * d2 := mul_le_mul_of_nonneg_left (le_of_lt h2) hn1
    _ < d1 * d2 := mul_lt_mul_of_pos_right h1 (lt_of_le_of_lt hn2 h2)

/-- Schur Cayley transform `w = (1 - z) / (1 + z)` maps the open right half-plane
    `x > 0` strictly into the open unit disk `|w|^2 < 1` and the imaginary axis
    `x = 0` onto the unit circle `|w|^2 = 1`! -/
theorem schur_cayley_transform_identity {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (x y : K) :
    let den2 := (1 + x) ^ 2 + y ^ 2
    let num2 := (1 - x) ^ 2 + y ^ 2
    den2 - num2 = 4 * x ∧
    (0 < x → num2 < den2) ∧
    (x = 0 → num2 = den2) := by
  intro den2 num2
  have hid : den2 - num2 = 4 * x := by simp only [den2, num2]; ring
  exact ⟨hid, fun hx => by linarith, fun hx => by rw [hx, mul_zero] at hid; linarith⟩

/-- Borel-Caratheodory / Harnack kernel bound for `0 ≤ r < R`:
    `(R - r) / (R + r) ≤ 1 ≤ (R + r) / (R - r)`, with exact product `1`. -/
theorem harnack_borel_caratheodory_kernel {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r R : K) (hr : 0 ≤ r) (hrR : r < R) :
    (R - r) / (R + r) ≤ 1 ∧
    1 ≤ (R + r) / (R - r) ∧
    ((R - r) / (R + r)) * ((R + r) / (R - r)) = 1 := by
  have hm : 0 < R - r := by linarith
  have hp : 0 < R + r := by linarith
  refine ⟨(div_le_one hp).mpr (by linarith), (one_le_div hm).mpr (by linarith), ?_⟩
  field_simp [ne_of_gt hm, ne_of_gt hp]
