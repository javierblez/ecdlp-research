namespace EisensteinVoronoi

/-- An Eisenstein integer `a + b * ω` in `ℤ[ω]`, where `ω² + ω + 1 = 0`. -/
structure Eisenstein where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Eisenstein

def zero : Eisenstein := ⟨0, 0⟩
def one : Eisenstein := ⟨1, 0⟩
def omega : Eisenstein := ⟨0, 1⟩

def add (x y : Eisenstein) : Eisenstein :=
  ⟨x.a + y.a, x.b + y.b⟩

def neg (x : Eisenstein) : Eisenstein :=
  ⟨-x.a, -x.b⟩

def sub (x y : Eisenstein) : Eisenstein :=
  ⟨x.a - y.a, x.b - y.b⟩

/-- Multiplication in `ℤ[ω]` using `ω² = -1 - ω`:
    `(a + bω)(c + dω) = (ac - bd) + (ad + bc - bd)ω`. -/
def mul (x y : Eisenstein) : Eisenstein :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Complex conjugation in `ℤ[ω]` (`conj(ω) = ω² = -1 - ω`). -/
def conj (x : Eisenstein) : Eisenstein :=
  ⟨x.a - x.b, -x.b⟩

instance : Zero Eisenstein := ⟨zero⟩
instance : One Eisenstein := ⟨one⟩
instance : Add Eisenstein := ⟨add⟩
instance : Neg Eisenstein := ⟨neg⟩
instance : Sub Eisenstein := ⟨sub⟩
instance : Mul Eisenstein := ⟨mul⟩
instance : OfNat Eisenstein n := ⟨⟨Int.ofNat n, 0⟩⟩

/-- Field norm `N(a + bω) = (a + bω)(a + bω²) = a² - ab + b²`. -/
def norm (x : Eisenstein) : Int :=
  x.a * x.a - x.a * x.b + x.b * x.b

/-- Symmetric bilinear form `I(z, v) = N(z + v) - N(z) - N(v) = 2 Re(z · conj(v))`. -/
def inner (z v : Eisenstein) : Int :=
  2 * z.a * v.a - z.a * v.b - z.b * v.a + 2 * z.b * v.b

theorem ext {x y : Eisenstein} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  simp only [mk.injEq]
  exact ⟨ha, hb⟩

theorem add_a (x y : Eisenstein) : (x + y).a = x.a + y.a := rfl
theorem add_b (x y : Eisenstein) : (x + y).b = x.b + y.b := rfl
theorem neg_a (x : Eisenstein) : (-x).a = -x.a := rfl
theorem neg_b (x : Eisenstein) : (-x).b = -x.b := rfl
theorem mul_a (x y : Eisenstein) : (x * y).a = x.a * y.a - x.b * y.b := rfl
theorem mul_b (x y : Eisenstein) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl
theorem zero_a : (0 : Eisenstein).a = 0 := rfl
theorem zero_b : (0 : Eisenstein).b = 0 := rfl
theorem two_a : (2 : Eisenstein).a = 2 := rfl
theorem two_b : (2 : Eisenstein).b = 0 := rfl

theorem omega_minimal_poly : omega * omega + omega + 1 = 0 := by
  apply ext <;> decide

theorem add_comm (x y : Eisenstein) : x + y = y + x := by
  apply ext
  · rw [add_a, add_a]; grind
  · rw [add_b, add_b]; grind

theorem add_assoc (x y z : Eisenstein) : (x + y) + z = x + (y + z) := by
  apply ext
  · simp only [add_a]; grind
  · simp only [add_b]; grind

theorem mul_comm (x y : Eisenstein) : x * y = y * x := by
  apply ext
  · simp only [mul_a]; grind
  · simp only [mul_b]; grind

theorem mul_assoc (x y z : Eisenstein) : (x * y) * z = x * (y * z) := by
  apply ext
  · simp only [mul_a, mul_b]; grind
  · simp only [mul_a, mul_b]; grind

theorem left_distrib (x y z : Eisenstein) : x * (y + z) = x * y + x * z := by
  apply ext
  · simp only [mul_a, add_a, add_b]; grind
  · simp only [mul_b, add_a, add_b]; grind

theorem mul_zero (x : Eisenstein) : x * 0 = 0 := by
  apply ext
  · simp only [mul_a, zero_a, zero_b]; grind
  · simp only [mul_b, zero_a, zero_b]; grind

theorem two_mul_eq (u : Eisenstein) : (2 : Eisenstein) * u = ⟨2 * u.a, 2 * u.b⟩ := by
  apply ext
  · simp only [mul_a, two_a, two_b]; grind
  · simp only [mul_b, two_a, two_b]; grind

theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  rcases Int.le_total 0 t with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -t := by omega
    have hmul : 0 ≤ (-t) * (-t) := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hmul

theorem sq_eq_zero_iff (t : Int) : t * t = 0 ↔ t = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact h1
  · intro h
    subst h
    rfl

theorem norm_four_mul_eq (x : Eisenstein) :
    4 * norm x = (2 * x.a - x.b) * (2 * x.a - x.b) + 3 * (x.b * x.b) := by
  unfold norm; grind

theorem norm_nonneg (x : Eisenstein) : 0 ≤ norm x := by
  have h4 := norm_four_mul_eq x
  have hs1 := sq_nonneg (2 * x.a - x.b)
  have hs2 := sq_nonneg x.b
  omega

theorem norm_eq_zero_iff (x : Eisenstein) : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 := norm_four_mul_eq x
    have hs1 := sq_nonneg (2 * x.a - x.b)
    have hs2 := sq_nonneg x.b
    have hzb : x.b * x.b = 0 := by omega
    have hza : (2 * x.a - x.b) * (2 * x.a - x.b) = 0 := by omega
    have hb : x.b = 0 := (sq_eq_zero_iff x.b).mp hzb
    have hab : 2 * x.a - x.b = 0 := (sq_eq_zero_iff (2 * x.a - x.b)).mp hza
    have ha : x.a = 0 := by omega
    exact ext ha hb
  · intro h
    subst h
    rfl

theorem norm_pos_of_ne_zero {x : Eisenstein} (hx : x ≠ 0) : 1 ≤ norm x := by
  have hnn := norm_nonneg x
  have hne : norm x ≠ 0 := fun hz => hx ((norm_eq_zero_iff x).mp hz)
  omega

theorem norm_two_mul (u : Eisenstein) : norm ((2 : Eisenstein) * u) = 4 * norm u := by
  unfold norm
  simp only [mul_a, mul_b, two_a, two_b]
  grind

theorem norm_neg (x : Eisenstein) : norm (-x) = norm x := by
  unfold norm
  simp only [neg_a, neg_b]
  grind

theorem norm_omega_mul (x : Eisenstein) : norm (omega * x) = norm x := by
  unfold norm
  simp only [mul_a, mul_b]
  change (0 * x.a - 1 * x.b) * (0 * x.a - 1 * x.b) -
      (0 * x.a - 1 * x.b) * (0 * x.b + 1 * x.a - 1 * x.b) +
      (0 * x.b + 1 * x.a - 1 * x.b) * (0 * x.b + 1 * x.a - 1 * x.b) =
    x.a * x.a - x.a * x.b + x.b * x.b
  grind

theorem norm_mul (x y : Eisenstein) : norm (x * y) = norm x * norm y := by
  unfold norm
  simp only [mul_a, mul_b]
  grind

theorem norm_add (z v : Eisenstein) : norm (z + v) = norm z + norm v + inner z v := by
  unfold norm inner
  simp only [add_a, add_b]
  grind

/-- Exact Lagrange / Cauchy-Schwarz identity in `ℤ[ω]`:
    `4 N(z) N(v) - I(z, v)² = 3 (z.a * v.b - z.b * v.a)²`. -/
theorem cauchy_schwarz_identity (z v : Eisenstein) :
    4 * norm z * norm v - inner z v * inner z v =
      3 * ((z.a * v.b - z.b * v.a) * (z.a * v.b - z.b * v.a)) := by
  unfold norm inner
  grind

theorem inner_sq_le (z v : Eisenstein) :
    inner z v * inner z v ≤ 4 * norm z * norm v := by
  have hid := cauchy_schwarz_identity z v
  have hsq := sq_nonneg (z.a * v.b - z.b * v.a)
  omega

/-- General Voronoi strict-containment lemma: if `4 * N(z) < N(v)`, then `N(z) < N(z + v)`. -/
theorem norm_lt_norm_add_of_four_mul_lt (z v : Eisenstein) (h : 4 * norm z < norm v) :
    norm z < norm (z + v) := by
  have hnz : 0 ≤ norm z := norm_nonneg z
  have hnv : 0 < norm v := by omega
  have hcs : inner z v * inner z v ≤ 4 * norm z * norm v := inner_sq_le z v
  have hstrict : 4 * norm z * norm v < norm v * norm v := Int.mul_lt_mul_of_pos_right h hnv
  have hsq_lt : inner z v * inner z v < norm v * norm v := Int.lt_of_le_of_lt hcs hstrict
  have hinner_gt : -norm v < inner z v := by
    by_cases hle : inner z v ≤ -norm v
    · have hge : norm v ≤ -inner z v := by omega
      have hnonneg : 0 ≤ norm v := by omega
      have hmul1 : norm v * norm v ≤ norm v * (-inner z v) :=
        Int.mul_le_mul_of_nonneg_left hge hnonneg
      have hmul2 : norm v * (-inner z v) ≤ (-inner z v) * (-inner z v) :=
        Int.mul_le_mul_of_nonneg_right hge (by omega)
      have hsq_ge : norm v * norm v ≤ inner z v * inner z v := by
        have htrans := Int.le_trans hmul1 hmul2
        rwa [Int.neg_mul_neg] at htrans
      omega
    · omega
  rw [norm_add]
  omega

/-- Main Theorem (Exact Eisenstein Voronoi half-scaling containment):
    For any principal ideal `Λ = α ℤ[ω]` of norm `r = N(α)`, any Eisenstein integer `u`
    with `16 * N(u) < N(α)` satisfies `N(2u) < N(2u + α w)` for every nonzero `w ∈ ℤ[ω]`. -/
theorem voronoi_half_scaling_containment
    (alpha u w : Eisenstein) (hw : w ≠ 0) (hu : 16 * norm u < norm alpha) :
    norm ((2 : Eisenstein) * u) < norm ((2 : Eisenstein) * u + alpha * w) := by
  have hnw : 1 ≤ norm w := norm_pos_of_ne_zero hw
  have hna : 0 ≤ norm alpha := norm_nonneg alpha
  have hmul_ge : norm alpha ≤ norm (alpha * w) := by
    rw [norm_mul]
    have h1 := Int.mul_le_mul_of_nonneg_left hnw hna
    simpa using h1
  have h4 : 4 * norm ((2 : Eisenstein) * u) < norm (alpha * w) := by
    rw [norm_two_mul]
    omega
  exact norm_lt_norm_add_of_four_mul_lt ((2 : Eisenstein) * u) (alpha * w) h4

/-- Principal-ideal formulation: for every nonzero `v ∈ α ℤ[ω]`,
    `16 * N(u) < N(α)` implies `N(2u) < N(2u + v)`. -/
theorem voronoi_half_scaling_ideal
    (alpha u v : Eisenstein) (hv : v ≠ 0) (hmem : ∃ w : Eisenstein, v = alpha * w)
    (hu : 16 * norm u < norm alpha) :
    norm ((2 : Eisenstein) * u) < norm ((2 : Eisenstein) * u + v) := by
  rcases hmem with ⟨w, rfl⟩
  have hw : w ≠ 0 := by
    intro h0
    subst h0
    exact hv (mul_zero alpha)
  exact voronoi_half_scaling_containment alpha u w hw hu

/-- Unscaled Voronoi containment: under the same hypothesis `16 * N(u) < N(α)`,
    `u` itself is also strictly the unique shortest representative of its coset `u + α ℤ[ω]`. -/
theorem voronoi_unscaled_containment
    (alpha u w : Eisenstein) (hw : w ≠ 0) (hu : 16 * norm u < norm alpha) :
    norm u < norm (u + alpha * w) := by
  have hnw : 1 ≤ norm w := norm_pos_of_ne_zero hw
  have hna : 0 ≤ norm alpha := norm_nonneg alpha
  have hnu : 0 ≤ norm u := norm_nonneg u
  have hmul_ge : norm alpha ≤ norm (alpha * w) := by
    rw [norm_mul]
    have h1 := Int.mul_le_mul_of_nonneg_left hnw hna
    simpa using h1
  have h4 : 4 * norm u < norm (alpha * w) := by omega
  exact norm_lt_norm_add_of_four_mul_lt u (alpha * w) h4

/-- Sharpness at the boundary `16 * N(u) = N(α)`:
    for `α = 4` (`N(α) = 16`), `u = 1` (`16 * N(u) = 16`), and `w = -1 ≠ 0`,
    `N(2u) = 4 = N(2u + α w)`, so the strict inequality `<` cannot be weakened to `≤`. -/
theorem voronoi_half_scaling_sharp :
    let alpha : Eisenstein := ⟨4, 0⟩
    let u : Eisenstein := ⟨1, 0⟩
    let w : Eisenstein := ⟨-1, 0⟩
    w ≠ 0 ∧ 16 * norm u = norm alpha ∧
      norm ((2 : Eisenstein) * u) = norm ((2 : Eisenstein) * u + alpha * w) := by
  refine ⟨by decide, by decide, by decide⟩

end Eisenstein
end EisensteinVoronoi
