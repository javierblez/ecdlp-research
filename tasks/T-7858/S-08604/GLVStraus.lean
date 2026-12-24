import Mathlib

/-!
# T-7858 (J0-GLV-Straus.1 / R904): 2D GLV-Shamir-Straus Evaluation, Signed-Digit Bounds, and G₆ Eigenvalue Identities

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) proving:

1. **Shamir-Straus 2D Evaluation & Inductive Correctness**:
   - `evalPairAux`, `evalPair`: MSB-first signed-digit pair evaluation in `ℤ × ℤ`.
   - `glvStrausAux`, `glvStrausEval`: 2D Shamir-Straus simultaneous scalar multiplication
     in any `AddCommGroup G`.
   - `glv_straus_aux_correct` & `glv_straus_list_correct`:
     `glvStrausEval P Q digits = (evalPair digits).1 • P + (evalPair digits).2 • Q`.
   - `glv_straus_precomp_table`: every digit pair `(b₁, b₂)` with `|b₁| ≤ 1, |b₂| ≤ 1`
     contributes `0` or `±R` for `R ∈ {P, Q, P + Q, P - Q}` (4-point lookup table).
2. **Exact `2^n` Signed-Digit Magnitude Bound**:
   - `evalPairAux_abs_le`: `|(evalPairAux acc digits).1| ≤ (|acc.1| + 1) * 2^digits.length - 1`
     (and identically for `.2`).
   - `evalPair_abs_lt_two_pow`: if every `(b₁, b₂) ∈ digits` satisfies `|b₁| ≤ 1 ∧ |b₂| ≤ 1`,
     then `|(evalPair digits).1| < 2 ^ digits.length` and `|(evalPair digits).2| < 2 ^ digits.length`.
3. **Doubling Savings**:
   - `glv_straus_doubling_saving`: for all `m ≥ 2`, `m + 1 < 2 * m` (strict doubling reduction
     of shared 2D Shamir-Straus over naive separate double-and-add) and exact step-count saving.
4. **`G₆` Eigenvalue Identities & GLV Reconstruction**:
   - `j0_g6_eigenvalue_identities`: over `ZMod r` (and any `CommRing R`), `λ² + λ + 1 = 0`
     implies `λ * (-1 - λ) = 1`, `λ ^ 3 = 1`, `(-λ) ^ 6 = 1`, and `(-1 - λ)² + (-1 - λ) + 1 = 0`.
   - `j0_glv_straus_reconstruct`: if `φ P = λ • P`, `r • P = 0`, and `k ≡ k₁ + k₂ * λ [ZMOD r]`
     with `evalPair digits = (k₁, k₂)`, then `glvStrausEval P (φ P) digits = k • P`.
   - `j0_automorphism_g6_action`: on `y² = x³ + b` over a field `F` with `β² + β + 1 = 0`,
     the order-6 CM map `(x, y) ↦ (β * x, -y)` preserves `y² = x³ + b` and has 6th iterate `id`.
-/

namespace J0GLVStraus

section ShamirStraus

/-- MSB-first accumulator evaluation of a signed-digit list `digits : List (ℤ × ℤ)`. -/
def evalPairAux (acc : ℤ × ℤ) : List (ℤ × ℤ) → ℤ × ℤ
  | [] => acc
  | (b₁, b₂) :: rest => evalPairAux (2 * acc.1 + b₁, 2 * acc.2 + b₂) rest

/-- Signed-digit pair value `(k₁, k₂) ∈ ℤ × ℤ` of an MSB-first list `digits : List (ℤ × ℤ)`. -/
def evalPair (digits : List (ℤ × ℤ)) : ℤ × ℤ :=
  evalPairAux (0, 0) digits

/-- MSB-first 2D Shamir-Straus simultaneous scalar multiplication accumulator in any `AddCommGroup G`. -/
def glvStrausAux {G : Type*} [AddCommGroup G] (P Q : G) (acc : G) : List (ℤ × ℤ) → G
  | [] => acc
  | (b₁, b₂) :: rest => glvStrausAux P Q ((2 : ℤ) • acc + (b₁ • P + b₂ • Q)) rest

/-- 2D Shamir-Straus simultaneous scalar multiplication evaluating `[k₁]P + [k₂]Q`
with one shared doubling per digit column. -/
def glvStrausEval {G : Type*} [AddCommGroup G] (P Q : G) (digits : List (ℤ × ℤ)) : G :=
  glvStrausAux P Q 0 digits

/-- Inductive invariant for 2D Shamir-Straus evaluation across arbitrary signed-digit lists. -/
theorem glv_straus_aux_correct {G : Type*} [AddCommGroup G] (P Q : G) :
    ∀ (digits : List (ℤ × ℤ)) (a₁ a₂ : ℤ),
      glvStrausAux P Q (a₁ • P + a₂ • Q) digits =
        (evalPairAux (a₁, a₂) digits).1 • P + (evalPairAux (a₁, a₂) digits).2 • Q
  | [], a₁, a₂ => rfl
  | (b₁, b₂) :: rest, a₁, a₂ => by
    have hstep :
        (2 : ℤ) • (a₁ • P + a₂ • Q) + (b₁ • P + b₂ • Q) =
          (2 * a₁ + b₁) • P + (2 * a₂ + b₂) • Q := by
      rw [smul_add, ← mul_zsmul, ← mul_zsmul, add_zsmul, add_zsmul]
      abel
    simp only [glvStrausAux, evalPairAux]
    rw [hstep]
    exact glv_straus_aux_correct P Q rest (2 * a₁ + b₁) (2 * a₂ + b₂)

/-- **Shamir-Straus list correctness (`glv_straus_list_correct`)**:
for any `AddCommGroup G`, points `P Q : G`, and any signed-digit list `digits : List (ℤ × ℤ)`,
`glvStrausEval P Q digits = (evalPair digits).1 • P + (evalPair digits).2 • Q`. -/
theorem glv_straus_list_correct {G : Type*} [AddCommGroup G] (P Q : G)
    (digits : List (ℤ × ℤ)) :
    glvStrausEval P Q digits = (evalPair digits).1 • P + (evalPair digits).2 • Q := by
  unfold glvStrausEval evalPair
  have h0 : (0 : G) = (0 : ℤ) • P + (0 : ℤ) • Q := by simp
  rw [h0]
  exact glv_straus_aux_correct P Q digits 0 0

/-- 4-point precomputation table sufficiency: for any digit pair `(b₁, b₂)` with `|b₁| ≤ 1`
and `|b₂| ≤ 1`, the column increment `b₁ • P + b₂ • Q` belongs to
`{0, ±P, ±Q, ±(P + Q), ±(P - Q)}`. -/
theorem glv_straus_precomp_table {G : Type*} [AddCommGroup G] (P Q : G)
    {b₁ b₂ : ℤ} (hb₁ : |b₁| ≤ 1) (hb₂ : |b₂| ≤ 1) :
    b₁ • P + b₂ • Q = 0 ∨
      b₁ • P + b₂ • Q = P ∨ b₁ • P + b₂ • Q = -P ∨
      b₁ • P + b₂ • Q = Q ∨ b₁ • P + b₂ • Q = -Q ∨
      b₁ • P + b₂ • Q = P + Q ∨ b₁ • P + b₂ • Q = -(P + Q) ∨
      b₁ • P + b₂ • Q = P - Q ∨ b₁ • P + b₂ • Q = -(P - Q) := by
  have h1 : b₁ = -1 ∨ b₁ = 0 ∨ b₁ = 1 := by
    rcases abs_le.mp hb₁ with ⟨hl, hu⟩
    omega
  have h2 : b₂ = -1 ∨ b₂ = 0 ∨ b₂ = 1 := by
    rcases abs_le.mp hb₂ with ⟨hl, hu⟩
    omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  · right; right; right; right; right; right; left; simp [neg_add_rev, add_comm]
  · right; right; left; simp
  · right; right; right; right; right; right; right; right; simp [sub_eq_add_neg, add_comm]
  · right; right; right; right; left; simp
  · left; simp
  · right; right; right; left; simp
  · right; right; right; right; right; right; right; left; simp [sub_eq_add_neg]
  · right; left; simp
  · right; right; right; right; right; left; simp

end ShamirStraus

section SignedDigitBounds

/-- Sharp accumulator magnitude bound for `evalPairAux`: if every digit pair `(b₁, b₂) ∈ digits`
satisfies `|b₁| ≤ 1` and `|b₂| ≤ 1`, then
`|(evalPairAux acc digits).1| ≤ (|acc.1| + 1) * 2 ^ digits.length - 1`
and `|(evalPairAux acc digits).2| ≤ (|acc.2| + 1) * 2 ^ digits.length - 1`. -/
theorem evalPairAux_abs_le :
    ∀ (digits : List (ℤ × ℤ)) (acc : ℤ × ℤ),
      (∀ d ∈ digits, |d.1| ≤ 1 ∧ |d.2| ≤ 1) →
      |(evalPairAux acc digits).1| ≤ (|acc.1| + 1) * (2 : ℤ) ^ digits.length - 1 ∧
        |(evalPairAux acc digits).2| ≤ (|acc.2| + 1) * (2 : ℤ) ^ digits.length - 1
  | [], acc, _ => by
    simp [evalPairAux]
  | (b₁, b₂) :: rest, acc, hbound => by
    have hhead : |b₁| ≤ 1 ∧ |b₂| ≤ 1 := hbound (b₁, b₂) (List.mem_cons_self ..)
    have htail : ∀ d ∈ rest, |d.1| ≤ 1 ∧ |d.2| ≤ 1 :=
      fun d hd => hbound d (List.mem_cons_of_mem _ hd)
    have ih := evalPairAux_abs_le rest (2 * acc.1 + b₁, 2 * acc.2 + b₂) htail
    have hstep1 : |2 * acc.1 + b₁| ≤ 2 * |acc.1| + 1 := by
      calc
        |2 * acc.1 + b₁| ≤ |2 * acc.1| + |b₁| := abs_add_le _ _
        _ = 2 * |acc.1| + |b₁| := by rw [abs_mul, show |(2 : ℤ)| = 2 by norm_num]
        _ ≤ 2 * |acc.1| + 1 := by linarith [hhead.1]
    have hstep2 : |2 * acc.2 + b₂| ≤ 2 * |acc.2| + 1 := by
      calc
        |2 * acc.2 + b₂| ≤ |2 * acc.2| + |b₂| := abs_add_le _ _
        _ = 2 * |acc.2| + |b₂| := by rw [abs_mul, show |(2 : ℤ)| = 2 by norm_num]
        _ ≤ 2 * |acc.2| + 1 := by linarith [hhead.2]
    have hpow_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ rest.length := by positivity
    simp only [evalPairAux, List.length_cons, pow_succ]
    constructor
    · calc
        |(evalPairAux (2 * acc.1 + b₁, 2 * acc.2 + b₂) rest).1|
            ≤ (|2 * acc.1 + b₁| + 1) * (2 : ℤ) ^ rest.length - 1 := ih.1
        _ ≤ (2 * |acc.1| + 2) * (2 : ℤ) ^ rest.length - 1 := by nlinarith
        _ = (|acc.1| + 1) * ((2 : ℤ) ^ rest.length * 2) - 1 := by ring
    · calc
        |(evalPairAux (2 * acc.1 + b₁, 2 * acc.2 + b₂) rest).2|
            ≤ (|2 * acc.2 + b₂| + 1) * (2 : ℤ) ^ rest.length - 1 := ih.2
        _ ≤ (2 * |acc.2| + 2) * (2 : ℤ) ^ rest.length - 1 := by nlinarith
        _ = (|acc.2| + 1) * ((2 : ℤ) ^ rest.length * 2) - 1 := by ring

/-- **Signed-digit `2^n` range bound (`evalPair_abs_lt_two_pow`)**:
if every digit pair `(b₁, b₂) ∈ digits` satisfies `|b₁| ≤ 1` and `|b₂| ≤ 1`, then
`|(evalPair digits).1| < 2 ^ digits.length` and `|(evalPair digits).2| < 2 ^ digits.length`. -/
theorem evalPair_abs_lt_two_pow (digits : List (ℤ × ℤ))
    (hbound : ∀ d ∈ digits, |d.1| ≤ 1 ∧ |d.2| ≤ 1) :
    |(evalPair digits).1| < (2 : ℤ) ^ digits.length ∧
      |(evalPair digits).2| < (2 : ℤ) ^ digits.length := by
  have h := evalPairAux_abs_le digits (0, 0) hbound
  unfold evalPair
  simp only [abs_zero, zero_add, one_mul] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Sharp achievability: the all-ones list of length `n` evaluates to `(2^n - 1, 2^n - 1)`. -/
theorem evalPair_replicate_one (n : ℕ) :
    evalPair (List.replicate n ((1 : ℤ), (1 : ℤ))) = ((2 : ℤ) ^ n - 1, (2 : ℤ) ^ n - 1) := by
  have haux : ∀ (k : ℕ) (a : ℤ),
      evalPairAux (a, a) (List.replicate k ((1 : ℤ), (1 : ℤ))) =
        ((a + 1) * (2 : ℤ) ^ k - 1, (a + 1) * (2 : ℤ) ^ k - 1) := by
    intro k
    induction k with
    | zero =>
      intro a
      simp [evalPairAux]
    | succ k ih =>
      intro a
      simp only [List.replicate_succ, evalPairAux]
      rw [ih (2 * a + 1), pow_succ]
      ext <;> ring
  have h0 := haux n 0
  simpa [evalPair] using h0

end SignedDigitBounds

section DoublingSavings

/-- Number of point doublings performed by `glvStrausEval` on a digit list `digits`. -/
def strausDoublings (digits : List (ℤ × ℤ)) : ℕ :=
  digits.length

/-- **Strict Shamir-Straus doubling saving (`glv_straus_doubling_saving`)**:
for any half-scalar bit-length `m ≥ 2`, a 2D Shamir-Straus JSF representation of length at most
`m + 1` requires strictly fewer doublings than naive separate evaluation (`m + 1 < 2 * m`),
saving at least `m - 1 ≥ 1` doublings. -/
theorem glv_straus_doubling_saving {m : ℕ} (hm : 2 ≤ m) :
    m + 1 < 2 * m ∧ 2 * m - (m + 1) = m - 1 := by
  omega

/-- Concrete list-level doubling saving: whenever `digits.length ≤ m + 1` and `m ≥ 2`,
`strausDoublings digits < 2 * m`. -/
theorem strausDoublings_lt_naive {m : ℕ} (hm : 2 ≤ m) (digits : List (ℤ × ℤ))
    (hlen : digits.length ≤ m + 1) :
    strausDoublings digits < 2 * m := by
  unfold strausDoublings
  omega

end DoublingSavings

section G6Eigenvalues

/-- **`G₆` eigenvalue identities over any commutative ring `R`**:
if `λ : R` satisfies the Eisenstein minimal polynomial `λ² + λ + 1 = 0`, then:
1. `λ * (-1 - λ) = 1` (multiplicative inverse is `λ² = -1 - λ`),
2. `λ ^ 3 = 1` (order-3 cube root of unity),
3. `(-λ) ^ 6 = 1` (order-6 `G₆` generator),
4. `(-1 - λ) ^ 2 + (-1 - λ) + 1 = 0` (Galois conjugate satisfies the same polynomial). -/
theorem g6_eigenvalue_identities_ring {R : Type*} [CommRing R] {lam : R}
    (hlam : lam ^ 2 + lam + 1 = 0) :
    lam * (-1 - lam) = 1 ∧
      lam ^ 3 = 1 ∧
      (-lam) ^ 6 = 1 ∧
      (-1 - lam) ^ 2 + (-1 - lam) + 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -hlam
  · linear_combination (lam - 1) * hlam
  · linear_combination (lam ^ 4 - lam ^ 3 + lam - 1) * hlam
  · linear_combination hlam

/-- **`G₆` eigenvalue identities on `ZMod r` (`j0_g6_eigenvalue_identities`)**:
for any modulus `r : ℕ` and `λ : ZMod r` with `λ² + λ + 1 = 0`, proves
`λ * (-1 - λ) = 1`, `λ ^ 3 = 1`, `(-λ) ^ 6 = 1`, and `(-1 - λ)² + (-1 - λ) + 1 = 0`. -/
theorem j0_g6_eigenvalue_identities {r : ℕ} {lam : ZMod r}
    (hlam : lam ^ 2 + lam + 1 = 0) :
    lam * (-1 - lam) = 1 ∧
      lam ^ 3 = 1 ∧
      (-lam) ^ 6 = 1 ∧
      (-1 - lam) ^ 2 + (-1 - lam) + 1 = 0 :=
  g6_eigenvalue_identities_ring hlam

/-- Integer congruence form of `j0_g6_eigenvalue_identities` modulo `r`:
if `(r : ℤ) ∣ lam ^ 2 + lam + 1`, then `(r : ℤ)` divides `lam * (-1 - lam) - 1`, `lam ^ 3 - 1`,
and `(-lam) ^ 6 - 1`. -/
theorem j0_g6_eigenvalue_identities_int {r : ℕ} {lam : ℤ}
    (hlam : (r : ℤ) ∣ lam ^ 2 + lam + 1) :
    (r : ℤ) ∣ (lam * (-1 - lam) - 1) ∧
      (r : ℤ) ∣ (lam ^ 3 - 1) ∧
      (r : ℤ) ∣ ((-lam) ^ 6 - 1) := by
  rcases hlam with ⟨c, hc⟩
  refine ⟨⟨-c, by linear_combination -hc⟩,
    ⟨(lam - 1) * c, by linear_combination (lam - 1) * hc⟩,
    ⟨(lam ^ 4 - lam ^ 3 + lam - 1) * c, by linear_combination (lam ^ 4 - lam ^ 3 + lam - 1) * hc⟩⟩

/-- **GLV-Straus scalar reconstruction**: on an `AddCommGroup G` with `r • P = 0` and
endomorphism `φ : G →+ G` acting on `P` as `φ P = lam • P`, if `digits` encodes `(k₁, k₂)`
satisfying `(r : ℤ) ∣ (k - (k₁ + k₂ * lam))`, then
`glvStrausEval P (φ P) digits = k • P`. -/
theorem j0_glv_straus_reconstruct {G : Type*} [AddCommGroup G]
    {r : ℕ} {P : G} (hrP : (r : ℤ) • P = 0)
    (φ : G →+ G) {lam k : ℤ} (hphi : φ P = lam • P)
    (digits : List (ℤ × ℤ))
    (hdecomp : (r : ℤ) ∣ (k - ((evalPair digits).1 + (evalPair digits).2 * lam))) :
    glvStrausEval P (φ P) digits = k • P := by
  rw [glv_straus_list_correct, hphi]
  rcases hdecomp with ⟨q, hq⟩
  have hk : k = (evalPair digits).1 + (evalPair digits).2 * lam + q * (r : ℤ) := by linarith
  rw [hk, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul, hrP, smul_zero, add_zero]

/-- Endomorphism `G₆` eigenvalue action on `⟨P⟩`: if `(r : ℤ) • P = 0`, `φ P = lam • P`,
and `(r : ℤ) ∣ lam ^ 2 + lam + 1`, then `φ (φ P) + φ P + P = 0` and `φ (φ (φ P)) = P`. -/
theorem j0_endo_cube_id {G : Type*} [AddCommGroup G]
    {r : ℕ} {P : G} (hrP : (r : ℤ) • P = 0)
    (φ : G →+ G) {lam : ℤ} (hphi : φ P = lam • P)
    (hlam : (r : ℤ) ∣ lam ^ 2 + lam + 1) :
    φ (φ P) + φ P + P = 0 ∧ φ (φ (φ P)) = P := by
  have hphi2 : φ (φ P) = (lam ^ 2) • P := by
    rw [hphi, map_zsmul, hphi, ← mul_zsmul, sq]
  have hphi3 : φ (φ (φ P)) = (lam ^ 3) • P := by
    rw [hphi2, map_zsmul, hphi, ← mul_zsmul]
    congr 1
    ring
  rcases hlam with ⟨c, hc⟩
  constructor
  · rw [hphi2, hphi]
    have hsum : (lam ^ 2) • P + lam • P + P = (lam ^ 2 + lam + 1) • P := by
      rw [add_zsmul, add_zsmul, one_zsmul]
    rw [hsum, hc, mul_comm, mul_zsmul, hrP, smul_zero]
  · rw [hphi3]
    have h3 : lam ^ 3 = 1 + ((lam - 1) * c) * (r : ℤ) := by linear_combination (lam - 1) * hc
    rw [h3, add_zsmul, one_zsmul, mul_zsmul, hrP, smul_zero, add_zero]

/-- Explicit affine `G₆` automorphism `(x, y) ↦ (β * x, -y)` on `j = 0` curve `y² = x³ + b`
over any field `F` with `β² + β + 1 = 0`: preserves the curve equation and has 6th iterate `id`. -/
theorem j0_automorphism_g6_action {F : Type*} [Field F] {b β x y : F}
    (hβ : β ^ 2 + β + 1 = 0) (hon : y ^ 2 = x ^ 3 + b) :
    (-y) ^ 2 = (β * x) ^ 3 + b ∧
      (β ^ 6 * x, (-1 : F) ^ 6 * y) = (x, y) := by
  have hids := g6_eigenvalue_identities_ring hβ
  have hβ3 : β ^ 3 = 1 := hids.2.1
  have hβ6 : β ^ 6 = 1 := by
    calc
      β ^ 6 = (β ^ 3) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hβ3]
      _ = 1 := one_pow 2
  have hneg6 : (-1 : F) ^ 6 = 1 := by norm_num
  constructor
  · rw [neg_sq, mul_pow, hβ3, one_mul, hon]
  · simp [hβ6, hneg6]

end G6Eigenvalues

end J0GLVStraus
