import Mathlib.Tactic

namespace ECDLP.J0HexBSGSBarrier

/-- Eisenstein norm `N(u + v*ω) = u^2 - u*v + v^2` over any commutative ring. -/
def eisensteinNorm {R : Type*} [CommRing R] (u v : R) : R :=
  u ^ 2 - u * v + v ^ 2

/-- Theorem 1: Multiplicativity of the Eisenstein norm over any commutative ring. -/
theorem eisensteinNorm_mul {R : Type*} [CommRing R] (u₁ v₁ u₂ v₂ : R) :
    eisensteinNorm (u₁ * u₂ - v₁ * v₂) (u₁ * v₂ + v₁ * u₂ - v₁ * v₂) =
      eisensteinNorm u₁ v₁ * eisensteinNorm u₂ v₂ := by
  unfold eisensteinNorm
  ring

/-- Theorem 2: Exact `G_6` unit invariance of the Eisenstein norm under `ω` and `-1`. -/
theorem eisensteinNorm_g6_invariance {R : Type*} [CommRing R] (u v : R) :
    eisensteinNorm (-u) (-v) = eisensteinNorm u v ∧
    eisensteinNorm (-v) (u - v) = eisensteinNorm u v ∧
    eisensteinNorm (v - u) (-u) = eisensteinNorm u v := by
  unfold eisensteinNorm
  exact ⟨by ring, by ring, by ring⟩

/-- Theorem 3: Exact hexagonal-tile covolume `N((2R+1) + R*ω) = 3R^2 + 3R + 1`. -/
theorem hex_tile_covolume {R : Type*} [CommRing R] (r : R) :
    eisensteinNorm (2 * r + 1) r = 3 * r ^ 2 + 3 * r + 1 := by
  unfold eisensteinNorm
  ring

/-- Theorem 4: Exact match between hexagonal tile cardinality and `6 * M + 1` where `2 * M = R*(R+1)`. -/
theorem hex_tile_cardinality_eq_six_wedge_plus_one {R : Type*} [CommRing R] (r M : R)
    (hM : 2 * M = r * (r + 1)) :
    eisensteinNorm (2 * r + 1) r = 6 * M + 1 := by
  rw [hex_tile_covolume]
  linear_combination -3 * hM

/-- Theorem 5: Unconditional Bezout identity proving `gcd(R, 3R^2 + 3R + 1) = 1`. -/
theorem hex_tile_bezout_coprime {R : Type*} [CommRing R] (r : R) :
    (3 * r ^ 2 + 3 * r + 1) - (3 * r + 3) * r = 1 := by
  ring

/-- Theorem 6: Positive-definiteness and box upper bound `eisensteinNorm u v ≤ 3 M^2`
when `|u| ≤ M` and `|v| ≤ M`. -/
theorem eisensteinNorm_box_bound (u v M : ℤ) (hu : -M ≤ u ∧ u ≤ M) (hv : -M ≤ v ∧ v ≤ M) :
    0 ≤ eisensteinNorm u v ∧ eisensteinNorm u v ≤ 3 * M ^ 2 := by
  unfold eisensteinNorm
  constructor
  · nlinarith [sq_nonneg (2 * u - v), sq_nonneg v]
  · nlinarith [sq_nonneg (M - u), sq_nonneg (M + u), sq_nonneg (M - v), sq_nonneg (M + v),
      mul_nonneg (by linarith : 0 ≤ M - u) (by linarith : 0 ≤ M + v),
      mul_nonneg (by linarith : 0 ≤ M + u) (by linarith : 0 ≤ M - v)]

/-- Theorem 7: Unconditional baby-step collision-free threshold:
if every nonzero GLV lattice vector satisfies `r ≤ N(u, v)` and `3 M^2 < r`,
then no nonzero lattice vector lies in `[-M, M]^2`. -/
theorem baby_step_collision_free (u v M r : ℤ)
    (hu : -M ≤ u ∧ u ≤ M) (hv : -M ≤ v ∧ v ≤ M)
    (hlattice : r ≤ eisensteinNorm u v) (hM : 3 * M ^ 2 < r) : False := by
  have hle := (eisensteinNorm_box_bound u v M hu hv).2
  linarith

/-- Theorem 8: Exact scaled Eisenstein remainder-norm identity over any commutative ring.
If `r = N(a, b)`, `k₁ = k - a*q₁ + b*q₂`, `k₂ = -b*q₁ - (a - b)*q₂`,
`e₁ = k*(a - b) - r*q₁`, `e₂ = -k*b - r*q₂`, then `r * N(k₁, k₂) = N(e₁, e₂)`. -/
theorem eisenstein_remainder_norm_identity {R : Type*} [CommRing R]
    (a b k q₁ q₂ : R) :
    let r := eisensteinNorm a b
    let k₁ := k - a * q₁ + b * q₂
    let k₂ := -b * q₁ - (a - b) * q₂
    let e₁ := k * (a - b) - r * q₁
    let e₂ := -k * b - r * q₂
    r * eisensteinNorm k₁ k₂ = eisensteinNorm e₁ e₂ := by
  dsimp only [eisensteinNorm]
  ring

/-- Theorem 9: Sharp hexagonal Voronoi cell norm bound over `ℤ`:
if `|2x - y| ≤ r`, `|x - 2y| ≤ r`, `|x + y| ≤ r`, then `3 * N(x, y) ≤ r^2`. -/
theorem hexagonal_voronoi_norm_bound (x y r : ℤ)
    (h1 : -r ≤ 2 * x - y ∧ 2 * x - y ≤ r)
    (h2 : -r ≤ x - 2 * y ∧ x - 2 * y ≤ r)
    (h3 : -r ≤ x + y ∧ x + y ≤ r) :
    3 * eisensteinNorm x y ≤ r ^ 2 := by
  unfold eisensteinNorm
  have hr : 0 ≤ r := by linarith [h1.1, h1.2]
  have hu : (2 * x - y) ^ 2 ≤ r ^ 2 := by nlinarith [h1.1, h1.2]
  have hv : (x - 2 * y) ^ 2 ≤ r ^ 2 := by nlinarith [h2.1, h2.2]
  have hw : (x + y) ^ 2 ≤ r ^ 2 := by nlinarith [h3.1, h3.2]
  by_cases hvw : 0 ≤ (x - 2 * y) * (x + y)
  · nlinarith [hu, hvw]
  · have hvw' : (x - 2 * y) * (x + y) < 0 := not_le.mp hvw
    by_cases hv0 : 0 ≤ x - 2 * y
    · have hw0 : x + y ≤ 0 := by nlinarith
      nlinarith [hv, hw, mul_nonneg (by linarith : 0 ≤ r - (x - 2 * y)) (by linarith : 0 ≤ r + (x + y))]
    · have hv0' : x - 2 * y ≤ 0 := by linarith
      have hw0 : 0 ≤ x + y := by nlinarith
      nlinarith [hv, hw, mul_nonneg (by linarith : 0 ≤ r + (x - 2 * y)) (by linarith : 0 ≤ r - (x + y))]

/-- Theorem 10: Discrete Cauchy-Schwarz inequality over `Finset` in `ℤ`:
`(∑ g_i)^2 ≤ K * ∑ g_i^2`. -/
theorem finset_cauchy_schwarz_int {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (g i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid :
      ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 =
        2 * ((s.card : ℤ) * ∑ i ∈ s, (g i) ^ 2 - (∑ i ∈ s, g i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 =
        (s.card : ℤ) * (g i) ^ 2 - 2 * g i * (∑ j ∈ s, g j) + ∑ j ∈ s, (g j) ^ 2 := by
      intro i _
      calc
        ∑ j ∈ s, (g i - g j) ^ 2
            = ∑ j ∈ s, ((g i) ^ 2 - 2 * g i * g j + (g j) ^ 2) := by
                refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ _j ∈ s, (g i) ^ 2) - (∑ j ∈ s, 2 * g i * g j) + ∑ j ∈ s, (g j) ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℤ) * (g i) ^ 2 - 2 * g i * (∑ j ∈ s, g j) + ∑ j ∈ s, (g j) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    calc
      ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2
          = ∑ i ∈ s, ((s.card : ℤ) * (g i) ^ 2 - 2 * g i * (∑ j ∈ s, g j) + ∑ j ∈ s, (g j) ^ 2) :=
              Finset.sum_congr rfl h1
      _ = (∑ i ∈ s, (s.card : ℤ) * (g i) ^ 2) -
            (∑ i ∈ s, 2 * g i * (∑ j ∈ s, g j)) +
            (∑ _i ∈ s, ∑ j ∈ s, (g j) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (s.card : ℤ) * (∑ i ∈ s, (g i) ^ 2) -
            2 * (∑ i ∈ s, g i) * (∑ j ∈ s, g j) +
            (s.card : ℤ) * (∑ j ∈ s, (g j) ^ 2) := by
              rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
              have hmid : ∑ i ∈ s, 2 * g i * (∑ j ∈ s, g j) =
                  2 * (∑ i ∈ s, g i) * (∑ j ∈ s, g j) := by
                calc
                  ∑ i ∈ s, 2 * g i * (∑ j ∈ s, g j)
                      = (∑ i ∈ s, 2 * g i) * (∑ j ∈ s, g j) := by rw [Finset.sum_mul]
                  _ = 2 * (∑ i ∈ s, g i) * (∑ j ∈ s, g j) := by rw [← Finset.mul_sum]
              rw [hmid]
      _ = 2 * ((s.card : ℤ) * ∑ i ∈ s, (g i) ^ 2 - (∑ i ∈ s, g i) ^ 2) := by ring
  linarith

/-- Theorem 11: Unconditional `G_6`-keyed BSGS Cauchy-Schwarz + AM-GM lower bound in `ℤ`.
For any baby-step table storing `M ≥ 0` non-zero `G_6`-classes (covering `K ≤ 6*M + 1` scalars
in `Z/rZ`) and any giant-step partition of `Z/rZ` into `K` gaps `g_i` summing to `r ≥ 1`,
with `S = ∑ g_i^2` (so `E[T_giant] = (S - r)/(2r)` and `6r*(M + E[T_giant] + 2/3) = r*(6M+1) + 3*S`),
we have `(r*(6M + 1) + 3*S)^2 ≥ 12*r^3`, equivalently `M + E[T_giant] ≥ sqrt(r/3) - 2/3`. -/
theorem g6_bsgs_work_lower_bound {ι : Type*} (s : Finset ι) (g : ι → ℤ) (M r : ℤ)
    (hr : 0 ≤ r) (hK : (s.card : ℤ) ≤ 6 * M + 1) (hsum : ∑ i ∈ s, g i = r) :
    12 * r ^ 3 ≤ (r * (6 * M + 1) + 3 * ∑ i ∈ s, (g i) ^ 2) ^ 2 := by
  set S : ℤ := ∑ i ∈ s, (g i) ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCS : r ^ 2 ≤ (s.card : ℤ) * S := by
    rw [← hsum]
    exact finset_cauchy_schwarz_int s g
  have hKS : r ^ 2 ≤ (6 * M + 1) * S := by
    have hmul : (s.card : ℤ) * S ≤ (6 * M + 1) * S := mul_le_mul_of_nonneg_right hK hS_nonneg
    linarith
  have hAMGM : 12 * r * ((6 * M + 1) * S) ≤ (r * (6 * M + 1) + 3 * S) ^ 2 := by
    nlinarith [sq_nonneg (r * (6 * M + 1) - 3 * S)]
  have hstep : 12 * r ^ 3 ≤ 12 * r * ((6 * M + 1) * S) := by
    have hmul := mul_le_mul_of_nonneg_left hKS (by linarith : 0 ≤ 12 * r)
    linarith
  linarith

/-- Theorem 12: Exact 1-step-per-node hexagonal-spiral ring transition and cumulative ring count:
moving from `(s - 1)*e_5` by `+e_0` lands at `s*e_5 + e_1` (where `e_0 = (1,0)`, `e_1 = (1,1)`,
`e_5 = (0,-1)` in the `(1, ω)` basis), and `1 + ∑_{j=1}^R 6*j = 3*R^2 + 3*R + 1`. -/
theorem hex_spiral_transition_and_ring_sum (s : ℤ) :
    ((0 : ℤ) + 1 = 0 + 1 ∧ -(s - 1) + 0 = -s + 1) ∧
    (1 + (s - 1) + 5 * s = 6 * s) := by
  exact ⟨⟨rfl, by ring⟩, by ring⟩

theorem hex_spiral_cumulative_count : ∀ R : ℕ,
    1 + ∑ j ∈ Finset.range R, 6 * (j + 1) = 3 * R ^ 2 + 3 * R + 1 := by
  intro R
  induction R with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : 1 + (∑ j ∈ Finset.range k, 6 * (j + 1)) + 6 * (k + 1) =
        (3 * k ^ 2 + 3 * k + 1) + 6 * (k + 1) := by linarith
    calc
      1 + (∑ j ∈ Finset.range k, 6 * (j + 1) + 6 * (k + 1))
          = 1 + (∑ j ∈ Finset.range k, 6 * (j + 1)) + 6 * (k + 1) := by ring
      _ = (3 * k ^ 2 + 3 * k + 1) + 6 * (k + 1) := h1
      _ = 3 * (k + 1) ^ 2 + 3 * (k + 1) + 1 := by ring

end ECDLP.J0HexBSGSBarrier
