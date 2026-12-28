import Mathlib.Tactic

namespace ECDLP.UIsomorphism

variable {K : Type*} [Field K]

/-- Affine point on the short Weierstrass curve `y^2 = x^3 + a*x + b`. -/
def OnSW (a b x y : K) : Prop := y ^ 2 = x ^ 3 + a * x + b

/-- The quantity `4*a^3 + 27*b^2` (discriminant up to the factor `-16`). -/
def disc0 (a b : K) : K := 4 * a ^ 3 + 27 * b ^ 2

/-- The j-invariant `1728 * (4*a^3) / (4*a^3 + 27*b^2)`. -/
def jInv (a b : K) : K := 1728 * (4 * a ^ 3) / disc0 a b

/-- The scaling map `psi_u (x, y) = (u^2*x, u^3*y)`. -/
def psi (u x y : K) : K × K := (u ^ 2 * x, u ^ 3 * y)

/-- x-coordinate of the affine chord/tangent sum with slope `lam`. -/
def addX (x₁ x₂ lam : K) : K := lam ^ 2 - x₁ - x₂

/-- y-coordinate of the affine chord/tangent sum with slope `lam`. -/
def addY (x₁ y₁ x₂ lam : K) : K := lam * (x₁ - addX x₁ x₂ lam) - y₁

theorem psi_sound {a b u x y : K} (h : OnSW a b x y) :
    OnSW (u ^ 4 * a) (u ^ 6 * b) (psi u x y).1 (psi u x y).2 := by
  unfold OnSW psi at *
  simp only
  have h' : (u ^ 3 * y) ^ 2 = u ^ 6 * (x ^ 3 + a * x + b) := by
    rw [← h]; ring
  rw [h']; ring

theorem psi_inv {u x y : K} (hu : u ≠ 0) :
    psi u⁻¹ (psi u x y).1 (psi u x y).2 = (x, y) := by
  unfold psi
  simp only [Prod.mk.injEq]
  constructor <;> field_simp

theorem psi_comp {u v x y : K} :
    psi v (psi u x y).1 (psi u x y).2 = psi (v * u) x y := by
  unfold psi
  simp only [Prod.mk.injEq]
  constructor <;> ring

theorem psi_neg {u x y : K} :
    psi u x (-y) = ((psi u x y).1, -(psi u x y).2) := by
  unfold psi
  simp only [Prod.mk.injEq]
  exact ⟨trivial, by ring⟩

/-- Chord-addition equivariance: the slope scales by `u`, and the sum
coordinates scale by `(u^2, u^3)`. -/
theorem psi_chord {u x₁ y₁ x₂ y₂ : K} (hu : u ≠ 0) (hx : x₂ ≠ x₁) :
    let lam := (y₂ - y₁) / (x₂ - x₁)
    let lam' := ((psi u x₂ y₂).2 - (psi u x₁ y₁).2) /
      ((psi u x₂ y₂).1 - (psi u x₁ y₁).1)
    lam' = u * lam ∧
      addX (psi u x₁ y₁).1 (psi u x₂ y₂).1 lam' = u ^ 2 * addX x₁ x₂ lam ∧
      addY (psi u x₁ y₁).1 (psi u x₁ y₁).2 (psi u x₂ y₂).1 lam' =
        u ^ 3 * addY x₁ y₁ x₂ lam := by
  simp only [psi, addX, addY]
  have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx
  have hlam : (u ^ 3 * y₂ - u ^ 3 * y₁) / (u ^ 2 * x₂ - u ^ 2 * x₁) =
      u * ((y₂ - y₁) / (x₂ - x₁)) := by
    field_simp
  refine ⟨hlam, ?_, ?_⟩ <;> rw [hlam] <;> ring

/-- Tangent-doubling equivariance for `E_{a,b} -> E_{u^4*a, u^6*b}`. -/
theorem psi_tangent {a u x y : K} (hu : u ≠ 0) (hy : y ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    let lam := (3 * x ^ 2 + a) / (2 * y)
    let lam' := (3 * (psi u x y).1 ^ 2 + u ^ 4 * a) / (2 * (psi u x y).2)
    lam' = u * lam ∧
      addX (psi u x y).1 (psi u x y).1 lam' = u ^ 2 * addX x x lam ∧
      addY (psi u x y).1 (psi u x y).2 (psi u x y).1 lam' =
        u ^ 3 * addY x y x lam := by
  simp only [psi, addX, addY]
  have hlam : (3 * (u ^ 2 * x) ^ 2 + u ^ 4 * a) / (2 * (u ^ 3 * y)) =
      u * ((3 * x ^ 2 + a) / (2 * y)) := by
    field_simp
  refine ⟨hlam, ?_, ?_⟩ <;> rw [hlam] <;> ring

theorem disc0_scaling (u a b : K) :
    disc0 (u ^ 4 * a) (u ^ 6 * b) = u ^ 12 * disc0 a b := by
  unfold disc0; ring

theorem jInv_scaling {u a b : K} (hu : u ≠ 0) :
    jInv (u ^ 4 * a) (u ^ 6 * b) = jInv a b := by
  unfold jInv
  rw [disc0_scaling]
  field_simp

/-- Exact converse j-classification on the generic stratum. -/
theorem jInv_eq_iff {a b a' b' : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hd : disc0 a b ≠ 0) (hd' : disc0 a' b' ≠ 0) :
    jInv a b = jInv a' b' ↔ a' ^ 3 * b ^ 2 = a ^ 3 * b' ^ 2 := by
  have h1728 : (1728 : K) ≠ 0 := by
    have : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [this]
    exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h3
  have h186 : (186624 : K) ≠ 0 := by
    have he : (186624 : K) = 2 ^ 8 * 3 ^ 6 := by norm_num
    rw [he]; exact mul_ne_zero (pow_ne_zero 8 h2) (pow_ne_zero 6 h3)
  unfold jInv disc0 at *
  constructor
  · intro h
    rw [div_eq_div_iff hd hd'] at h
    have h' : (186624 : K) * (a' ^ 3 * b ^ 2) =
        186624 * (a ^ 3 * b' ^ 2) := by
      linear_combination -h
    exact mul_left_cancel₀ h186 h'
  · intro h
    rw [div_eq_div_iff hd hd']
    linear_combination (-186624 : K) * h

/-- The explicit quadratic-twist witness. Note the correct ratio is
`d = (a*b')/(a'*b)`: it satisfies `d^2 = a'/a` and `d^3 = b'/b` under
`a'^3*b^2 = a^3*b'^2`. (The reciprocal ratio satisfies the reverse
identities `a = d^2*a'` and `b = d^3*b'`.) -/
theorem twist_witness {a b a' b' : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (h : a' ^ 3 * b ^ 2 = a ^ 3 * b' ^ 2) :
    let d := (a * b') / (a' * b)
    d ≠ 0 ∧ a' = d ^ 2 * a ∧ b' = d ^ 3 * b ∧
      a = ((a' * b) / (a * b')) ^ 2 * a' ∧
      b = ((a' * b) / (a * b')) ^ 3 * b' := by
  simp only
  refine ⟨div_ne_zero (mul_ne_zero ha hb') (mul_ne_zero ha' hb), ?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero 2 (mul_ne_zero ha' hb))]
    linear_combination h
  · rw [div_pow, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero 3 (mul_ne_zero ha' hb))]
    linear_combination (b * b') * h
  · rw [div_pow, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero 2 (mul_ne_zero ha hb'))]
    linear_combination -h
  · rw [div_pow, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero 3 (mul_ne_zero ha hb'))]
    linear_combination -(b * b') * h

theorem jInv_eq_zero_iff {a b : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hd : disc0 a b ≠ 0) :
    jInv a b = 0 ↔ a = 0 := by
  have h1728 : (1728 : K) ≠ 0 := by
    have he : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [he]; exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  unfold jInv
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · have : a ^ 3 = 0 := by
        have h4 : (4 : K) ≠ 0 := by
          have he : (4 : K) = 2 ^ 2 := by norm_num
          rw [he]; exact pow_ne_zero 2 h2
        exact (mul_eq_zero.mp (mul_eq_zero.mp h |>.resolve_left h1728)).resolve_left h4
      exact pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0) |>.mp this
    · exact absurd h hd
  · intro h
    left
    rw [h]; simp

theorem jInv_eq_1728_iff {a b : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hd : disc0 a b ≠ 0) :
    jInv a b = 1728 ↔ b = 0 := by
  have h1728 : (1728 : K) ≠ 0 := by
    have he : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [he]; exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  have h27 : (27 : K) ≠ 0 := by
    have he : (27 : K) = 3 ^ 3 := by norm_num
    rw [he]; exact pow_ne_zero 3 h3
  unfold jInv disc0 at *
  constructor
  · intro h
    rw [div_eq_iff hd] at h
    have h' : (1728 * 27 : K) * b ^ 2 = 0 := by linear_combination -h
    have hb2 : b ^ 2 = 0 :=
      (mul_eq_zero.mp h').resolve_left (mul_ne_zero h1728 h27)
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hb2
  · intro h
    have ha : a ≠ 0 := by
      intro ha0
      apply hd
      rw [ha0, h]; simp
    rw [h] at hd ⊢
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] at hd ⊢
    have h4 : (4 : K) ≠ 0 := by
      have he : (4 : K) = 2 ^ 2 := by norm_num
      rw [he]; exact pow_ne_zero 2 h2
    field_simp [ha, h4]

/-- Order-6 automorphism on the `a = 0` (j = 0) stratum:
`(x, y) -> (beta*x, -y)` with `beta^2 + beta + 1 = 0`. -/
theorem order6_automorphism {b beta : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    let phi : K × K → K × K := fun p => (beta * p.1, -p.2)
    (∀ x y, OnSW 0 b x y → OnSW 0 b (phi (x, y)).1 (phi (x, y)).2) ∧
    (∀ p, phi (phi (phi (phi (phi (phi p))))) = p) ∧
    (∀ p, phi (phi (phi p)) = (p.1, -p.2)) ∧
    phi (1, 0) ≠ (1, 0) ∧ phi (phi (1, 0)) ≠ (1, 0) ∧
    phi (phi (phi (0, 1))) ≠ (0, 1) := by
  simp only
  have hbeta3 : beta ^ 3 = 1 := by
    have : beta ^ 3 - 1 = (beta - 1) * (beta ^ 2 + beta + 1) := by ring
    rw [hbeta, mul_zero] at this
    exact eq_of_sub_eq_zero this
  have hbeta1 : beta ≠ 1 := by
    intro h
    exact h3 (by linear_combination hbeta - (beta + 2) * h)
  have hbeta2 : beta ^ 2 ≠ 1 := by
    intro h
    have hb : beta = -2 := by linear_combination hbeta - h
    rw [hb] at hbeta
    exact h3 (by linear_combination hbeta)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    unfold OnSW at *
    have : (-y) ^ 2 = (beta * x) ^ 3 + 0 * (beta * x) + b := by
      rw [show (beta * x) ^ 3 = beta ^ 3 * x ^ 3 by ring, hbeta3]
      linear_combination h
    exact this
  · rintro ⟨x, y⟩
    simp only [Prod.mk.injEq]
    constructor
    · have : beta * (beta * (beta * (beta * (beta * (beta * x))))) =
          beta ^ 6 * x := by ring
      rw [this, show beta ^ 6 = (beta ^ 3) ^ 2 by ring, hbeta3]; simp
    · simp
  · rintro ⟨x, y⟩
    simp only [Prod.mk.injEq]
    constructor
    · have : beta * (beta * (beta * x)) = beta ^ 3 * x := by ring
      rw [this, hbeta3]; simp
    · simp
  · simp only [Prod.mk.injEq, mul_one, neg_zero, ne_eq, not_and]
    intro h
    exact absurd h hbeta1
  · simp only [Prod.mk.injEq, mul_one, neg_zero, ne_eq, not_and]
    intro h
    have hsq : beta ^ 2 = 1 := by linear_combination h
    exact absurd hsq hbeta2
  · simp only [Prod.mk.injEq, mul_zero, neg_neg, ne_eq, not_and]
    intro _
    exact fun h => h2 (by linear_combination -h)

/-- Order-4 automorphism on the `b = 0` (j = 1728) stratum:
`(x, y) -> (-x, i*y)` with `i^2 = -1`. -/
theorem order4_automorphism {a i : K} (h2 : (2 : K) ≠ 0)
    (hi : i ^ 2 = -1) :
    let phi : K × K → K × K := fun p => (-p.1, i * p.2)
    (∀ x y, OnSW a 0 x y → OnSW a 0 (phi (x, y)).1 (phi (x, y)).2) ∧
    (∀ p, phi (phi (phi (phi p))) = p) ∧
    (∀ p, phi (phi p) = (p.1, -p.2)) ∧
    phi (0, 1) ≠ (0, 1) ∧ phi (phi (0, 1)) ≠ (0, 1) := by
  simp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    unfold OnSW at *
    have : (i * y) ^ 2 = (-x) ^ 3 + a * (-x) + 0 := by
      have e : (i * y) ^ 2 = i ^ 2 * y ^ 2 := by ring
      rw [e, hi]
      linear_combination -h
    exact this
  · rintro ⟨x, y⟩
    simp only [Prod.mk.injEq]
    constructor
    · simp
    · have : i * (i * (i * (i * y))) = (i ^ 2) ^ 2 * y := by ring
      rw [this, hi]; simp
  · rintro ⟨x, y⟩
    simp only [Prod.mk.injEq]
    constructor
    · simp
    · have : i * (i * y) = i ^ 2 * y := by ring
      rw [this, hi]; ring
  · simp only [Prod.mk.injEq, neg_zero, ne_eq, not_and]
    intro _ h
    have hi1 : i = 1 := by simpa using h
    rw [hi1] at hi
    simp only [one_pow] at hi
    exact h2 (by linear_combination hi)
  · simp only [Prod.mk.injEq, neg_neg, ne_eq, not_and]
    intro _
    have : i * (i * (1 : K)) = -1 := by
      have e : i * (i * (1 : K)) = i ^ 2 := by ring
      rw [e, hi]
    rw [this]
    exact fun h => h2 (by linear_combination -h)

end ECDLP.UIsomorphism
