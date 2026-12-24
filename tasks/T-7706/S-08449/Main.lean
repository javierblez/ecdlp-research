import Mathlib

namespace ECDLP.R899J0

section F3

variable {R : Type*} [CommRing R]

/-- Elementary symmetric polynomials in three variables. -/
def e1 (x1 x2 x3 : R) : R := x1 + x2 + x3
def e2 (x1 x2 x3 : R) : R := x1 * x2 + x2 * x3 + x3 * x1
def e3 (x1 x2 x3 : R) : R := x1 * x2 * x3

/-- The `a = 0` Semaev `f_3` polynomial in elementary-symmetric form:
`f3 b x1 x2 x3 = e2^2 - 4*e1*e3 - 4*b*e1` for `y^2 = x^3 + b`. -/
def f3 (b x1 x2 x3 : R) : R :=
  e2 x1 x2 x3 ^ 2 - 4 * e1 x1 x2 x3 * e3 x1 x2 x3 - 4 * b * e1 x1 x2 x3

/-- Expanded monomial form of `f3` showing every monomial has total degree
`≡ 1 (mod 3)` (degrees are `4` or `1`). -/
lemma f3_expanded (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 =
      x1 ^ 2 * x2 ^ 2 + x2 ^ 2 * x3 ^ 2 + x3 ^ 2 * x1 ^ 2
        - 2 * (x1 ^ 2 * x2 * x3 + x1 * x2 ^ 2 * x3 + x1 * x2 * x3 ^ 2)
        - 4 * b * (x1 + x2 + x3) := by
  unfold f3 e1 e2 e3
  ring

/-- A monomial whose total degree is congruent to `1 mod 3` is multiplied by
`β` when each variable is scaled by `β` with `β^3 = 1`. -/
lemma scale_monomial_mod_one {β : R} (hβ : β ^ 3 = 1) (i j k : ℕ)
    (hdeg : (i + j + k) % 3 = 1) (x1 x2 x3 : R) :
    (β * x1) ^ i * (β * x2) ^ j * (β * x3) ^ k =
      β * (x1 ^ i * x2 ^ j * x3 ^ k) := by
  have hpow : β ^ (i + j + k) = β := by
    have hsplit : i + j + k = 3 * ((i + j + k) / 3) + 1 := by
      have := Nat.div_add_mod (i + j + k) 3
      omega
    rw [hsplit, pow_add, pow_mul, hβ, one_pow, one_mul, pow_one]
  have hpowcombine : β ^ i * β ^ j * β ^ k = β ^ (i + j + k) := by
    rw [← pow_add, ← pow_add]
  calc
    (β * x1) ^ i * (β * x2) ^ j * (β * x3) ^ k
        = (β ^ i * x1 ^ i) * (β ^ j * x2 ^ j) * (β ^ k * x3 ^ k) := by
          rw [mul_pow, mul_pow, mul_pow]
    _ = (β ^ i * β ^ j * β ^ k) * (x1 ^ i * x2 ^ j * x3 ^ k) := by ring
    _ = β ^ (i + j + k) * (x1 ^ i * x2 ^ j * x3 ^ k) := by rw [hpowcombine]
    _ = β * (x1 ^ i * x2 ^ j * x3 ^ k) := by rw [hpow]

/-- Exact quasi-equivariance for `f3` on `a = 0` curves: scaling all three
`x`-coordinates by a cube root of unity `β` multiplies `f3` by `β`. -/
theorem f3_scale {β : R} (hβ : β ^ 3 = 1) (b x1 x2 x3 : R) :
    f3 b (β * x1) (β * x2) (β * x3) = β * f3 b x1 x2 x3 := by
  rw [f3_expanded, f3_expanded]
  have h22 : (β * x1) ^ 2 * (β * x2) ^ 2 = β * (x1 ^ 2 * x2 ^ 2) := by
    simpa using scale_monomial_mod_one hβ 2 2 0 (by norm_num) x1 x2 x3
  have h022 : (β * x2) ^ 2 * (β * x3) ^ 2 = β * (x2 ^ 2 * x3 ^ 2) := by
    simpa using scale_monomial_mod_one hβ 0 2 2 (by norm_num) x1 x2 x3
  have h202 : (β * x3) ^ 2 * (β * x1) ^ 2 = β * (x3 ^ 2 * x1 ^ 2) := by
    simpa [mul_comm] using scale_monomial_mod_one hβ 2 0 2 (by norm_num) x1 x2 x3
  have h211 : (β * x1) ^ 2 * (β * x2) * (β * x3) =
      β * (x1 ^ 2 * x2 * x3) := by
    simpa using scale_monomial_mod_one hβ 2 1 1 (by norm_num) x1 x2 x3
  have h121 : (β * x1) * (β * x2) ^ 2 * (β * x3) =
      β * (x1 * x2 ^ 2 * x3) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      scale_monomial_mod_one hβ 1 2 1 (by norm_num) x1 x2 x3
  have h112 : (β * x1) * (β * x2) * (β * x3) ^ 2 =
      β * (x1 * x2 * x3 ^ 2) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      scale_monomial_mod_one hβ 1 1 2 (by norm_num) x1 x2 x3
  have hx1 : (β * x1) = β * x1 := rfl
  have hx2 : (β * x2) = β * x2 := rfl
  have hx3 : (β * x3) = β * x3 := rfl
  rw [h22, h022, h202, h211, h121, h112]
  ring

/-- Zero-locus stability under the order-3 scaling, for `β^3 = 1` and `β ≠ 1`. -/
theorem f3_zero_iff_scale {F : Type*} [Field F] {β : F} (hβ : β ^ 3 = 1)
    (_hβne : β ≠ 1) (b x1 x2 x3 : F) :
    f3 b (β * x1) (β * x2) (β * x3) = 0 ↔ f3 b x1 x2 x3 = 0 := by
  rw [f3_scale hβ]
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0] at hβ
    norm_num at hβ
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hβ0
  · intro h
    simp [h]

end F3

section Eigen

variable {r : ℕ} [hr : Fact (Nat.Prime r)]

lemma two_ne_zero_zmod (hr3 : 3 < r) : (2 : ZMod r) ≠ 0 := by
  intro h
  have hdvd : r ∣ 2 := by
    have hzero : ((2 : ℕ) : ZMod r) = 0 := by simpa using h
    exact (ZMod.natCast_eq_zero_iff 2 r).mp hzero
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvd with h1 | h2
  · exact hr.out.ne_one h1
  · omega

lemma three_ne_zero_zmod (hr3 : 3 < r) : (3 : ZMod r) ≠ 0 := by
  intro h
  have hdvd : r ∣ 3 := by
    have hzero : ((3 : ℕ) : ZMod r) = 0 := by simpa using h
    exact (ZMod.natCast_eq_zero_iff 3 r).mp hzero
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h1 | h3
  · exact hr.out.ne_one h1
  · omega

theorem lambda_cube_eq_one {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    lam ^ 3 = 1 := by
  calc lam ^ 3 = (lam - 1) * (lam ^ 2 + lam + 1) + 1 := by ring
    _ = 1 := by rw [hlam]; ring

theorem lambda_ne_one (hr3 : 3 < r) {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) : lam ≠ 1 := by
  intro h
  rw [h] at hlam
  apply three_ne_zero_zmod hr3
  linear_combination hlam

theorem lambda_ne_zero {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    lam ≠ 0 := by
  intro h
  rw [h] at hlam
  norm_num at hlam

theorem lambda_mul_lambda_sq {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    lam * lam ^ 2 = 1 := by
  calc lam * lam ^ 2 = lam ^ 3 := by ring
    _ = 1 := lambda_cube_eq_one hlam

/-- The eigenvalue `λ` is invertible with inverse `λ²` when `λ³ = 1`. -/
theorem lambda_inv_eq_sq {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    lam⁻¹ = lam ^ 2 := by
  have hmul := lambda_mul_lambda_sq hlam
  have hne := lambda_ne_zero hlam
  calc lam⁻¹ = lam⁻¹ * 1 := by ring
    _ = lam⁻¹ * (lam * lam ^ 2) := by rw [hmul]
    _ = (lam⁻¹ * lam) * lam ^ 2 := by ring
    _ = 1 * lam ^ 2 := by rw [inv_mul_cancel₀ hne]
    _ = lam ^ 2 := by ring

theorem isUnit_lambda {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    IsUnit lam :=
  ⟨⟨lam, lam ^ 2, lambda_mul_lambda_sq hlam, by
      rw [mul_comm]; exact lambda_mul_lambda_sq hlam⟩, rfl⟩

/-- Eigen-orbit iteration: if a linear endomorphism `φ` sends `P` to
`λ • P`, then `φ^j P = (λ^j) • P`. -/
theorem eigen_orbit_iterate {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (φ : G →ₗ[ZMod r] G) (P : G) (lam : ZMod r)
    (hP : φ P = lam • P) (j : ℕ) :
    (φ ^ j) P = (lam ^ j) • P := by
  induction j with
  | zero =>
      simp
  | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hP, smul_smul,
        pow_succ]

/-- Eigen-orbit log structure: for a `ZMod r`-linear log functional `l`,
`φ(P) = λ • P` implies `l(φ^j P) = λ^j * l(P)`. -/
theorem eigen_orbit_log_structure {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (φ : G →ₗ[ZMod r] G) (l : G →ₗ[ZMod r] ZMod r) (P : G) (lam : ZMod r)
    (hP : φ P = lam • P) (j : ℕ) :
    l ((φ ^ j) P) = (lam ^ j) * l P := by
  rw [eigen_orbit_iterate φ P lam hP j]
  simp [smul_eq_mul]

/-- A-priori orbit-sum row: the three eigen-orbit logs sum to
`(1 + λ + λ²) * L = 0` when `λ² + λ + 1 = 0`. -/
theorem orbit_sum_row_eq_zero {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0)
    (L : ZMod r) : L + lam * L + lam ^ 2 * L = 0 := by
  linear_combination L * hlam

/-- Scalar form of the free orbit-sum relation over a `j = 0` eigen-orbit:
`l P + l(φ P) + l(φ² P) = (1 + λ + λ²) l P = 0`. -/
theorem orbit_sum_logs_eq_zero {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (φ : G →ₗ[ZMod r] G) (l : G →ₗ[ZMod r] ZMod r) (P : G) (lam : ZMod r)
    (hlam : lam ^ 2 + lam + 1 = 0) (hP : φ P = lam • P) :
    l P + l (φ P) + l ((φ ^ 2) P) = 0 := by
  rw [hP, eigen_orbit_iterate φ P lam hP 2]
  have h1 : l P + l (lam • P) + l ((lam ^ 2) • P) =
      l P + lam * l P + lam ^ 2 * l P := by
    simp [map_smul]
  rw [h1]
  exact orbit_sum_row_eq_zero hlam (l P)

end Eigen

section FoldIndependence

variable {r : ℕ} [hr : Fact (Nat.Prime r)]

/-- Fold/shift operator on coefficient vectors indexed by an orbit set:
`foldShift σ c x = c (σ x)`. -/
def foldShift {X : Type*} (σ : X → X) (c : X → ZMod r) : X → ZMod r :=
  fun x => c (σ x)

/-- Singleton-orbit fold independence: if the support of `c` hits an orbit
`{x0, σ x0, σ² x0}` exactly once (say `c x0 ≠ 0` and the other two coordinates
vanish) and `σ³ x0 = x0`, then `c`, `foldShift σ c`, and
`foldShift σ (foldShift σ c)` are linearly independent over `ZMod r`. -/
theorem fold_rows_independent {X : Type*} (σ : X → X) (c : X → ZMod r)
    (x0 : X) (hσ3 : σ (σ (σ x0)) = x0)
    (hc0 : c x0 ≠ 0) (hc1 : c (σ x0) = 0) (hc2 : c (σ (σ x0)) = 0)
    (α β γ : ZMod r)
    (hlin : α • c + β • foldShift σ c +
        γ • foldShift σ (foldShift σ c) = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  let x1 := σ x0
  let x2 := σ (σ x0)
  have h01 := congrFun hlin x0
  have h02 := congrFun hlin x1
  have h03 := congrFun hlin x2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, foldShift,
    Pi.zero_apply, hc1, hc2, mul_zero, add_zero, zero_add, x1, x2,
    hσ3] at h01 h02 h03
  have hα : α * c x0 = 0 := by
    -- at x0: c=αc0, foldShift c=c(σx0)=0, foldShift² c=c(σ²x0)=0
    simpa [mul_assoc] using h01
  have hγ : γ * c x0 = 0 := by
    -- at x1: c=0, foldShift c=c(x2)=0, foldShift² c=c(σ³x0)=c x0
    simpa [mul_assoc, hσ3, hc2, hc0] using h02
  have hβ : β * c x0 = 0 := by
    -- at x2: c=0, foldShift c=c(x0), foldShift² c=c(σx0)=0
    simpa [mul_assoc, hσ3, hc1, hc0] using h03
  have hα0 : α = 0 := (mul_eq_zero.mp hα).resolve_right hc0
  have hβ0 : β = 0 := (mul_eq_zero.mp hβ).resolve_right hc0
  have hγ0 : γ = 0 := (mul_eq_zero.mp hγ).resolve_right hc0
  exact ⟨hα0, hβ0, hγ0⟩

end FoldIndependence

end ECDLP.R899J0
