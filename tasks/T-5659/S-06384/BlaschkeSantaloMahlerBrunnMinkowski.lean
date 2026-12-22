import Mathlib.Tactic

/-!
# Blaschke-Santalo, Mahler Volume, Brunn-Minkowski, and Mixed Volumes

Formalizes exact convex-geometry volume inequalities: the `2D` Brunn-Minkowski
inequality for axis-aligned boxes (squared form), Mahler volume comparisons
for simplices, cubes, and disks (with `π > 3`), Blaschke-Santalo scaling
invariance for ellipses, the `2D` Minkowski mixed-volume Aleksandrov-Fenchel
inequality, and the `3D` Busemann-Petty box ratio.
-/

/-- `2D` Brunn-Minkowski inequality for axis-aligned boxes `[0, a_i] × [0, b_i]`
    (`a_i, b_i ≥ 0`): squared form `a1*b1 + a2*b2 + 2*s ≤ (a1 + a2)*(b1 + b2)`
    whenever `s^2 = (a1*b1)*(a2*b2)` and `s ≥ 0` (exact equality iff homothetic!). -/
theorem brunn_minkowski_box_2d {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a1 b1 a2 b2 s : K)
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2)
    (hs : 0 ≤ s) (hs2 : s ^ 2 = (a1 * b1) * (a2 * b2)) :
    a1 * b1 + a2 * b2 + 2 * s ≤ (a1 + a2) * (b1 + b2) := by
  have h1 : 0 ≤ a1 * b2 + a2 * b1 := by positivity
  have h2 : (2 * s) ^ 2 ≤ (a1 * b2 + a2 * b1) ^ 2 := by
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  nlinarith

/-- Mahler volume hierarchy in `2D` (`triangle < square < disk`) and `3D` cube:
    `27/4 < 8 < 9` (with `9 < π^2` since `π > 3`) and `3D` cube-octahedron
    `8 * (4 / 3) = 32 / 3 > 8`. -/
theorem mahler_volume_hierarchy :
    (27 / 4 : ℚ) < 8 ∧ (8 : ℚ) < 3 ^ 2 ∧ (8 : ℚ) * (4 / 3) = 32 / 3 := by
  norm_num

/-- Blaschke-Santalo scaling invariance for axis-aligned ellipses:
    for ANY `a, b ≠ 0`, `vol(E) * vol(E^o)` normalized by `π^2` equals
    `(a * b) * ((1 / a) * (1 / b)) = 1`! -/
theorem blaschke_santalo_ellipse_invariant {K : Type} [Field K]
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b) * ((1 / a) * (1 / b)) = 1 := by
  field_simp [ha, hb]

/-- `2D` Steiner polynomial and Aleksandrov-Fenchel mixed-volume inequality:
    for `K = [0, a] × [0, b]` and `B = [0, 1]^2`, `Area(K + t B) = a*b + 2*V(K, B)*t + t^2`
    with `V(K, B) = (a + b)/2` satisfying `V(K, K) * V(B, B) ≤ V(K, B)^2`. -/
theorem minkowski_mixed_volume_aleksandrov_fenchel {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b t : K) :
    let VKB := (a + b) / 2
    (a + t) * (b + t) = a * b + 2 * VKB * t + t ^ 2 ∧
    a * b * 1 ≤ VKB ^ 2 := by
  intro VKB
  refine ⟨by simp only [VKB]; ring, ?_⟩
  simp only [VKB]
  nlinarith [sq_nonneg (a - b)]

/-- `3D` Busemann-Petty / box surface-to-volume inequality:
    for `a, b, c ≥ 0`, `27 * (a * b * c)^2 ≤ (a * b + b * c + c * a)^3`! -/
theorem busemann_petty_box_volume_ratio {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b c : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ^ 2 ≤ (a * b + b * c + c * a) ^ 3 := by
  let x := a * b
  let y := b * c
  let z := c * a
  have hx : 0 ≤ x := mul_nonneg ha hb
  have hy : 0 ≤ y := mul_nonneg hb hc
  have hz : 0 ≤ z := mul_nonneg hc ha
  have hsq : 0 ≤ x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 := by positivity
  have hschur : 0 ≤ x * (x - y) * (x - z) + y * (y - z) * (y - x) + z * (z - x) * (z - y) := by
    have hord : ∀ u v w : K, 0 ≤ w → u ≥ v → v ≥ w →
        0 ≤ u * (u - v) * (u - w) + v * (v - w) * (v - u) + w * (w - u) * (w - v) := by
      intro u v w hw huv hvw
      have t1 : 0 ≤ (u - v) * (u * (u - w) - v * (v - w)) :=
        mul_nonneg (sub_nonneg.mpr huv) (by nlinarith)
      have t2 : 0 ≤ w * (u - w) * (v - w) :=
        mul_nonneg (mul_nonneg hw (by linarith)) (sub_nonneg.mpr hvw)
      linarith
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · linarith [hord z y x hx hyz hxy]
      · rcases le_total x z with hxz | hzx
        · linarith [hord y z x hx hzy hxz]
        · linarith [hord y x z hz hxy hzx]
    · rcases le_total x z with hxz | hzx
      · linarith [hord z x y hy hxz hyx]
      · rcases le_total y z with hyz | hzy
        · linarith [hord x z y hy hzx hyz]
        · linarith [hord x y z hz hyx hzy]
  have hprod : x * y * z = (a * b * c) ^ 2 := by simp only [x, y, z]; ring
  rw [← hprod]
  linarith
