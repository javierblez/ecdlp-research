import Mathlib

namespace SolinasTNAF

/-- Elements of the Koblitz Frobenius ring `ℤ[τ]` where `τ² - μ*τ + 2 = 0` (`μ ∈ {-1, +1}`),
represented by integer coordinates `(a, b)` for `a + b * τ`. -/
@[ext]
structure ZTau (μ : ℤ) where
  a : ℤ
  b : ℤ
deriving DecidableEq, Repr

namespace ZTau

variable {μ : ℤ}

def zero : ZTau μ := ⟨0, 0⟩
def one : ZTau μ := ⟨1, 0⟩
def tau : ZTau μ := ⟨0, 1⟩
def add (x y : ZTau μ) : ZTau μ := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZTau μ) : ZTau μ := ⟨-x.a, -x.b⟩
def sub (x y : ZTau μ) : ZTau μ := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZTau μ) : ZTau μ :=
  ⟨x.a * y.a - 2 * x.b * y.b, x.a * y.b + x.b * y.a + μ * x.b * y.b⟩

/-- Frobenius conjugation `conj(a + bτ) = (a + μb) - bτ`. -/
def conj (x : ZTau μ) : ZTau μ := ⟨x.a + μ * x.b, -x.b⟩

/-- Frobenius trace `Tr(a + bτ) = 2a + μb`. -/
def trace (x : ZTau μ) : ℤ := 2 * x.a + μ * x.b

/-- Algebraic norm `N(a + bτ) = a² + μab + 2b²`. -/
def norm (x : ZTau μ) : ℤ := x.a ^ 2 + μ * x.a * x.b + 2 * x.b ^ 2

instance : Zero (ZTau μ) := ⟨zero⟩
instance : One (ZTau μ) := ⟨one⟩
instance : Add (ZTau μ) := ⟨add⟩
instance : Neg (ZTau μ) := ⟨neg⟩
instance : Sub (ZTau μ) := ⟨sub⟩
instance : Mul (ZTau μ) := ⟨mul⟩

@[simp] lemma zero_a : (0 : ZTau μ).a = 0 := rfl
@[simp] lemma zero_b : (0 : ZTau μ).b = 0 := rfl
@[simp] lemma one_a : (1 : ZTau μ).a = 1 := rfl
@[simp] lemma one_b : (1 : ZTau μ).b = 0 := rfl
@[simp] lemma tau_a : (tau (μ := μ)).a = 0 := rfl
@[simp] lemma tau_b : (tau (μ := μ)).b = 1 := rfl
@[simp] lemma add_a (x y : ZTau μ) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : ZTau μ) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : ZTau μ) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : ZTau μ) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : ZTau μ) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : ZTau μ) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : ZTau μ) : (x * y).a = x.a * y.a - 2 * x.b * y.b := rfl
@[simp] lemma mul_b (x y : ZTau μ) : (x * y).b = x.a * y.b + x.b * y.a + μ * x.b * y.b := rfl

/-- (1) `ℤ[τ]` forms a commutative ring for any integer `μ`. -/
instance : CommRing (ZTau μ) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Characteristic equation of Frobenius: `τ² - μ·τ + 2 = 0`. -/
theorem tau_char_poly :
    tau (μ := μ) * tau - ⟨μ, 0⟩ * tau + ⟨2, 0⟩ = 0 := by
  ext <;> simp [tau] <;> ring

/-- `x + conj(x) = Tr(x)`. -/
theorem add_conj_eq_trace (x : ZTau μ) :
    x + x.conj = ⟨x.trace, 0⟩ := by
  ext <;> simp [conj, trace] <;> ring

/-- `x * conj(x) = N(x)` for `μ ∈ {-1, +1}` (i.e. `μ² = 1`). -/
theorem mul_conj_eq_norm (x : ZTau μ) :
    x * x.conj = ⟨x.norm, 0⟩ := by
  ext
  · simp [conj, norm]; ring
  · simp [conj]; ring

/-- Exact norm multiplicativity: `N(x * y) = N(x) * N(y)` (valid for all `μ : ℤ`). -/
theorem norm_mul (x y : ZTau μ) :
    (x * y).norm = x.norm * y.norm := by
  simp [norm]
  ring

/-- Positive-definiteness of `N(a, b) = a² + μab + 2b²` for `μ² = 1`: `0 ≤ N(x)`. -/
theorem norm_nonneg (hμ : μ ^ 2 = 1) (x : ZTau μ) :
    0 ≤ x.norm := by
  have h4 : 4 * x.norm = (2 * x.a + μ * x.b) ^ 2 + 7 * x.b ^ 2 := by
    simp [norm]
    linear_combination (-x.b ^ 2) * hμ
  nlinarith [sq_nonneg (2 * x.a + μ * x.b), sq_nonneg x.b]

/-- `N(x) = 0 ↔ x = 0` when `μ² = 1`. -/
theorem norm_eq_zero_iff (hμ : μ ^ 2 = 1) (x : ZTau μ) :
    x.norm = 0 ↔ x = 0 := by
  constructor
  · intro hn
    have h4 : 4 * x.norm = (2 * x.a + μ * x.b) ^ 2 + 7 * x.b ^ 2 := by
      simp [norm]
      linear_combination (-x.b ^ 2) * hμ
    have hb : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a + μ * x.b), sq_nonneg x.b]
    rw [hb] at h4
    have ha : x.a = 0 := by nlinarith [sq_nonneg x.a]
    ext <;> assumption
  · intro hx
    subst hx
    simp [norm]

/-- `N(τ) = 2`. -/
theorem norm_tau : (tau (μ := μ)).norm = 2 := by
  simp [norm, tau]

/-- (2) Exact `τ`-divisibility characterization: `τ ∣ (a + bτ) ↔ 2 ∣ a`,
with explicit quotient `(b + μ*(a/2), -(a/2))`. -/
theorem tau_dvd_iff (hμ : μ ^ 2 = 1) (x : ZTau μ) :
    (∃ q : ZTau μ, x = tau * q) ↔ (2 : ℤ) ∣ x.a := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨-q.b, ?_⟩
    have ha := congrArg ZTau.a hq
    simp [tau] at ha
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨⟨x.b + μ * k, -k⟩, ?_⟩
    ext
    · simp [tau]; linarith
    · simp [tau]

/-- (3) Solinas (2000) Lemma 22 rounding bound:
For any rational residual `(η0, η1) ∈ [-1/2, 1/2]²` and `μ ∈ {-1, +1}`, there exists an
integer adjustment `(h0, h1) ∈ {(0,0), (1,0), (-1,0), (0,μ), (0,-μ)}` such that the
rounded error `(d0, d1) = (η0 - h0, η1 - h1)` satisfies
`d0² + μ*d0*d1 + 2*d1² ≤ 4/7`. -/
theorem solinas_rounding_norm_bound
    (hμ : μ = 1 ∨ μ = -1) (η0 η1 : ℚ)
    (h0_lo : (-1 : ℚ) / 2 ≤ η0) (h0_hi : η0 ≤ 1 / 2)
    (h1_lo : (-1 : ℚ) / 2 ≤ η1) (h1_hi : η1 ≤ 1 / 2) :
    ∃ h0 h1 : ℤ,
      (η0 - h0) ^ 2 + (μ : ℚ) * (η0 - h0) * (η1 - h1) + 2 * (η1 - h1) ^ 2 ≤ 4 / 7 := by
  rcases hμ with rfl | rfl
  · -- Case μ = 1
    by_cases c1 : 2 * η0 + η1 ≥ 1
    · by_cases c2 : η0 - 3 * η1 < -1
      · refine ⟨0, 1, ?_⟩; push_cast; nlinarith
      · refine ⟨1, 0, ?_⟩; push_cast; nlinarith
    · by_cases c3 : 2 * η0 + η1 < -1
      · by_cases c4 : η0 - 3 * η1 ≥ 1
        · refine ⟨0, -1, ?_⟩; push_cast; nlinarith
        · refine ⟨-1, 0, ?_⟩; push_cast; nlinarith
      · by_cases c5 : η0 + 4 * η1 ≥ 2
        · refine ⟨0, 1, ?_⟩; push_cast; nlinarith
        · by_cases c6 : η0 + 4 * η1 < -2
          · refine ⟨0, -1, ?_⟩; push_cast; nlinarith
          · refine ⟨0, 0, ?_⟩
            push_cast
            by_cases hx : 0 ≤ η0 <;> by_cases hy : 0 ≤ η1
            · nlinarith
            · by_cases hxy : η0 + η1 ≤ 0 <;> nlinarith
            · by_cases hxy : η0 + η1 ≤ 0 <;> nlinarith
            · nlinarith
  · -- Case μ = -1
    by_cases c1 : 2 * η0 - η1 ≥ 1
    · by_cases c2 : η0 + 3 * η1 < -1
      · refine ⟨0, -1, ?_⟩; push_cast; nlinarith
      · refine ⟨1, 0, ?_⟩; push_cast; nlinarith
    · by_cases c3 : 2 * η0 - η1 < -1
      · by_cases c4 : η0 + 3 * η1 ≥ 1
        · refine ⟨0, 1, ?_⟩; push_cast; nlinarith
        · refine ⟨-1, 0, ?_⟩; push_cast; nlinarith
      · by_cases c5 : η0 - 4 * η1 ≥ 2
        · refine ⟨0, -1, ?_⟩; push_cast; nlinarith
        · by_cases c6 : η0 - 4 * η1 < -2
          · refine ⟨0, 1, ?_⟩; push_cast; nlinarith
          · refine ⟨0, 0, ?_⟩
            push_cast
            by_cases hx : 0 ≤ η0 <;> by_cases hy : 0 ≤ η1
            · by_cases hxy : η0 - η1 ≤ 0 <;> nlinarith
            · nlinarith
            · nlinarith
            · by_cases hxy : η0 - η1 ≤ 0 <;> nlinarith

/-- (4a) TNAF step existence with adjacent-zero property:
For every `x : ZTau μ` (with `μ² = 1`), either:
- `2 ∣ x.a`, so digit `r = 0` and `x = τ * q`; OR
- `¬ 2 ∣ x.a`, so there exists `r ∈ {1, -1}` and `q : ZTau μ` with `x - r = τ * q`
  AND `2 ∣ q.a` (meaning the next TNAF digit is forced to be `0`, guaranteeing no two
  adjacent nonzero digits). -/
theorem tnaf_step_exists (hμ : μ ^ 2 = 1) (x : ZTau μ) :
    ((2 : ℤ) ∣ x.a ∧ ∃ q : ZTau μ, x = tau * q) ∨
    (∃ r : ℤ, (r = 1 ∨ r = -1) ∧ ∃ q : ZTau μ, x - ⟨r, 0⟩ = tau * q ∧ (2 : ℤ) ∣ q.a) := by
  by_cases h2 : (2 : ℤ) ∣ x.a
  · left
    exact ⟨h2, (tau_dvd_iff hμ x).2 h2⟩
  · right
    have hmod : x.a % 2 = 1 := by omega
    by_cases h4 : (x.a - 2 * x.b) % 4 = 1
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hdvd : (2 : ℤ) ∣ (x - ⟨1, 0⟩).a := by
        simp; omega
      obtain ⟨q, hq⟩ := (tau_dvd_iff hμ (x - ⟨1, 0⟩)).2 hdvd
      refine ⟨q, hq, ?_⟩
      have ha := congrArg ZTau.a hq
      have hb := congrArg ZTau.b hq
      simp [tau] at ha hb
      have hμ_cases : μ = 1 ∨ μ = -1 := by
        have : (μ - 1) * (μ + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
      rcases hμ_cases with rfl | rfl <;> omega
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hdvd : (2 : ℤ) ∣ (x - ⟨-1, 0⟩).a := by
        simp; omega
      obtain ⟨q, hq⟩ := (tau_dvd_iff hμ (x - ⟨-1, 0⟩)).2 hdvd
      refine ⟨q, hq, ?_⟩
      have ha := congrArg ZTau.a hq
      have hb := congrArg ZTau.b hq
      simp [tau] at ha hb
      have hμ_cases : μ = 1 ∨ μ = -1 := by
        have : (μ - 1) * (μ + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
      rcases hμ_cases with rfl | rfl <;> omega

/-- (4b) Exact TNAF digit uniqueness modulo `τ²`:
If `r1, r2 ∈ {-1, 0, 1}` and `x - r1 = τ * q1`, `x - r2 = τ * q2` with both `r1 ≠ 0 → 2 ∣ q1.a`
and `r2 ≠ 0 → 2 ∣ q2.a`, then `r1 = r2`. -/
theorem tnaf_digit_unique (hμ : μ ^ 2 = 1) (x q1 q2 : ZTau μ) (r1 r2 : ℤ)
    (hr1 : r1 = -1 ∨ r1 = 0 ∨ r1 = 1)
    (hr2 : r2 = -1 ∨ r2 = 0 ∨ r2 = 1)
    (h1 : x - ⟨r1, 0⟩ = tau * q1)
    (h2 : x - ⟨r2, 0⟩ = tau * q2)
    (hz1 : r1 ≠ 0 → (2 : ℤ) ∣ q1.a)
    (hz2 : r2 ≠ 0 → (2 : ℤ) ∣ q2.a) :
    r1 = r2 := by
  have ha1 := congrArg ZTau.a h1
  have hb1 := congrArg ZTau.b h1
  have ha2 := congrArg ZTau.a h2
  have hb2 := congrArg ZTau.b h2
  simp [tau] at ha1 hb1 ha2 hb2
  have hμ_cases : μ = 1 ∨ μ = -1 := by
    have : (μ - 1) * (μ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
  rcases hr1 with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl
  · rfl
  · have := hz1 (by norm_num); rcases hμ_cases with rfl | rfl <;> omega
  · have := hz1 (by norm_num); have := hz2 (by norm_num); rcases hμ_cases with rfl | rfl <;> omega
  · have := hz2 (by norm_num); rcases hμ_cases with rfl | rfl <;> omega
  · rfl
  · have := hz2 (by norm_num); rcases hμ_cases with rfl | rfl <;> omega
  · have := hz1 (by norm_num); have := hz2 (by norm_num); rcases hμ_cases with rfl | rfl <;> omega
  · have := hz1 (by norm_num); rcases hμ_cases with rfl | rfl <;> omega
  · rfl

/-- (4c) Exact TNAF norm-descent recurrence:
Whenever `x - r = τ * q`, we have `2 * N(q) = N(x - r) = N(x) - r * Tr(x) + r²`. -/
theorem tnaf_norm_recurrence (x q : ZTau μ) (r : ℤ) (h : x - ⟨r, 0⟩ = tau * q) :
    2 * q.norm = (x - ⟨r, 0⟩).norm ∧
    2 * q.norm = x.norm - r * x.trace + r ^ 2 := by
  have hn : (x - ⟨r, 0⟩).norm = (tau * q).norm := congrArg ZTau.norm h
  rw [norm_mul, norm_tau] at hn
  constructor
  · linarith
  · have hexp : (x - ⟨r, 0⟩).norm = x.norm - r * x.trace + r ^ 2 := by
      simp [norm, trace]; ring
    linarith

/-- (4d) Explicit integer norm-descent inequality:
For `μ² = 1`, `r ∈ {-1, 0, 1}`, and `x - r = τ * q`:
`(2 * N(q) - N(x) - r²)² ≤ 4 * N(x)` (equivalent to `N(q) ≤ N(x)/2 + √(N(x)) + 1/2`),
and for all `x` with `N(x) ≥ 6`, `N(q) < N(x)` (strict descent guaranteeing TNAF termination). -/
theorem tnaf_norm_descent_bound (hμ : μ ^ 2 = 1) (x q : ZTau μ) (r : ℤ)
    (hr : r = -1 ∨ r = 0 ∨ r = 1) (h : x - ⟨r, 0⟩ = tau * q) :
    (2 * q.norm - x.norm - r ^ 2) ^ 2 ≤ 4 * x.norm ∧
    (6 ≤ x.norm → q.norm < x.norm) := by
  have hrec := (tnaf_norm_recurrence x q r h).2
  have htr : x.trace ^ 2 ≤ 4 * x.norm := by
    have h4 : 4 * x.norm = x.trace ^ 2 + 7 * x.b ^ 2 := by
      simp [norm, trace]
      linear_combination (-x.b ^ 2) * hμ
    nlinarith [sq_nonneg x.b]
  have hr2 : r ^ 2 ≤ 1 := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hsq : (2 * q.norm - x.norm - r ^ 2) ^ 2 ≤ 4 * x.norm := by
    have heq : 2 * q.norm - x.norm - r ^ 2 = -(r * x.trace) := by linarith
    rw [heq]
    rcases hr with rfl | rfl | rfl
    · simpa using htr
    · simp; exact norm_nonneg hμ x
    · simpa using htr
  refine ⟨hsq, ?_⟩
  intro hge
  nlinarith

end ZTau

end SolinasTNAF
