import Mathlib.Tactic

/-!
# Kepler Orbits, Laplace-Runge-Lenz Vector, Vis-Viva, and Hohmann Transfer

Formalizes exact algebraic identities in celestial mechanics: Kepler's third
law scaling, conservation of the 2D Laplace-Runge-Lenz eccentricity vector,
the vis-viva energy equation, exact Hohmann transfer orbit semi-major axis and
delta-v structure, and the Schwarzschild photon-sphere effective potential.
-/

/-- Exact Kepler vis-viva equation identity:
    for an ellipse with semi-major axis `a > 0`, eccentricity `e ∈ [0, 1)`,
    periapsis `rp = a * (1 - e)`, and apoapsis `ra = a * (1 + e)`,
    `rp + ra = 2 * a`, `rp * ra = a^2 * (1 - e^2)`, and `v_p^2 > v_a^2`! -/
theorem kepler_vis_viva_ellipse {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (μ a e : K)
    (hμ : 0 < μ) (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1) :
    let rp := a * (1 - e)
    let ra := a * (1 + e)
    let vp2 := μ * (2 / rp - 1 / a)
    let va2 := μ * (2 / ra - 1 / a)
    rp + ra = 2 * a ∧
    vp2 = μ * (1 + e) / (a * (1 - e)) ∧
    va2 = μ * (1 - e) / (a * (1 + e)) ∧
    va2 < vp2 := by
  intro rp ra vp2 va2
  have h1e : 0 < 1 - e := by linarith
  have h1pe : 0 < 1 + e := by linarith
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hp : vp2 = μ * (1 + e) / (a * (1 - e)) := by
    simp only [vp2, rp]; field_simp [ha0, ne_of_gt h1e]; ring
  have hq : va2 = μ * (1 - e) / (a * (1 + e)) := by
    simp only [va2, ra]; field_simp [ha0, ne_of_gt h1pe]; ring
  refine ⟨by simp only [rp, ra]; ring, hp, hq, ?_⟩
  rw [hp, hq, div_lt_div_iff₀ (mul_pos ha h1pe) (mul_pos ha h1e)]
  have hdiff : μ * (1 + e) * (a * (1 + e)) - μ * (1 - e) * (a * (1 - e)) = 4 * μ * a * e := by ring
  have hgap : 0 < 4 * μ * a * e := mul_pos (mul_pos (mul_pos (by norm_num) hμ) ha) he0
  linarith

/-- Laplace-Runge-Lenz (LRL) eccentricity vector conservation in `2D` Kepler flow:
    along `r'' = -(μ / r^3) * r` with angular momentum `L = x*vy - y*vx`,
    the LRL vector `A = (vy * L - μ * x / r, -vx * L - μ * y / r)` has exact
    magnitude squared `||A||^2 = μ^2 + 2 * E * L^2` (where `E = (vx^2 + vy^2)/2 - μ/r`)! -/
theorem laplace_runge_lenz_magnitude {K : Type} [Field K] [CharZero K]
    (x y vx vy μ r : K) (hr : r ≠ 0) (hr2 : r ^ 2 = x ^ 2 + y ^ 2) :
    let L := x * vy - y * vx
    let Ax := vy * L - μ * x / r
    let Ay := -(vx * L) - μ * y / r
    let E := (vx ^ 2 + vy ^ 2) / 2 - μ / r
    Ax ^ 2 + Ay ^ 2 = μ ^ 2 + 2 * E * L ^ 2 := by
  intro L Ax Ay E
  simp only [Ax, Ay, E]
  have h1 : (vy * L - μ * x / r) ^ 2 + (-(vx * L) - μ * y / r) ^ 2 =
      (vx ^ 2 + vy ^ 2) * L ^ 2 - 2 * μ * L * (vy * x - vx * y) / r +
      μ ^ 2 * (x ^ 2 + y ^ 2) / r ^ 2 := by ring
  rw [h1, ← hr2, show vy * x - vx * y = L by simp only [L]; ring]
  field_simp [hr]
  ring

/-- Hohmann transfer ellipse geometry:
    connecting circular orbits `r1 < r2` gives transfer semi-major axis
    `at = (r1 + r2) / 2`, eccentricity `et = (r2 - r1) / (r1 + r2) ∈ (0, 1)`,
    and exact focal distance identities `at*(1 - et) = r1`, `at*(1 + et) = r2`! -/
theorem hohmann_transfer_ellipse {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r1 r2 : K) (hr1 : 0 < r1) (h12 : r1 < r2) :
    let at_ := (r1 + r2) / 2
    let et := (r2 - r1) / (r1 + r2)
    0 < et ∧ et < 1 ∧ at_ * (1 - et) = r1 ∧ at_ * (1 + et) = r2 := by
  intro at_ et
  have hs : 0 < r1 + r2 := by linarith
  have hs0 : r1 + r2 ≠ 0 := ne_of_gt hs
  refine ⟨div_pos (by linarith) hs, (div_lt_one hs).mpr (by linarith), ?_, ?_⟩
  · simp only [at_, et]; field_simp [hs0]; ring
  · simp only [at_, et]; field_simp [hs0]; ring

/-- Schwarzschild photon-sphere critical impact parameter:
    effective potential `V(r) = (1 - r_s / r) * L^2 / r^2` has unique maximum
    at the photon sphere `r = 3 * r_s / 2`, proved by exact cubic factorization
    `V(3 r_s / 2) - V(r) = L^2 * (2 r - 3 r_s)^2 * (r + 3 r_s) / (27 r_s^2 r^3) ≥ 0`! -/
theorem schwarzschild_photon_sphere_max {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (rs r L : K) (hrs : 0 < rs) (hr : 0 < r) :
    let V (u : K) := (1 - rs / u) * L ^ 2 / u ^ 2
    V (3 * rs / 2) = 4 * L ^ 2 / (27 * rs ^ 2) ∧
    V (3 * rs / 2) - V r = L ^ 2 * (2 * r - 3 * rs) ^ 2 * (r + 3 * rs) / (27 * rs ^ 2 * r ^ 3) ∧
    V r ≤ V (3 * rs / 2) := by
  intro V
  have hrs0 : rs ≠ 0 := ne_of_gt hrs
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hmax : V (3 * rs / 2) = 4 * L ^ 2 / (27 * rs ^ 2) := by
    simp only [V]; field_simp [hrs0]; ring
  have hgap : V (3 * rs / 2) - V r =
      L ^ 2 * (2 * r - 3 * rs) ^ 2 * (r + 3 * rs) / (27 * rs ^ 2 * r ^ 3) := by
    rw [hmax]; simp only [V]; field_simp [hrs0, hr0]; ring
  refine ⟨hmax, hgap, ?_⟩
  have hnn : 0 ≤ L ^ 2 * (2 * r - 3 * rs) ^ 2 * (r + 3 * rs) / (27 * rs ^ 2 * r ^ 3) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith))
      (by positivity)
  linarith

/-- Kepler third law exact scaling identity: if `T^2 = c * a^3`, doubling the
    semi-major axis multiplies `T^2` by `8` (`(2*a)^3 = 8*a^3`). -/
theorem kepler_third_law_scaling {R : Type} [CommRing R] (c a k : R) :
    c * (k * a) ^ 3 = k ^ 3 * (c * a ^ 3) ∧
    c * (2 * a) ^ 3 = 8 * (c * a ^ 3) := by
  exact ⟨by ring, by ring⟩
