import Mathlib.Tactic

/-!
# T-9912 (D-08): Elliptic Formal Group Law Truncation and Smart–Satoh–Araki Kernel Linearization

Machine-checks the short-Weierstrass elliptic formal group law `F(t₁, t₂)` for
`E_{a,b} : y^2 = x^3 + a*x + b` (in local coordinates `t = -x/y`, `w = -1/y`, where
`w = t^3 + a*t*w^2 + b*w^3`) and its exact linearization on the `p`-adic kernel
`E_1(R) = {t = p * u}` over any `[CommRing R]` with `p^2 = 0`, instantiated on `ZMod (p^2)`:

1. **Local curve expansion & invariant differential (mod `t^11` and `t^8`):**
   - `wTrunc a b t = t^3 + a*t^7 + b*t^9` satisfies `w = t^3 + a*t*w^2 + b*w^3` mod `t^11`.
   - `ω/dt = (1 - 2*a*t*w - 3*b*w^2)^{-1} = 1 + 2*a*t^4 + 3*b*t^6` mod `t^8`.
   *(Note on exact Silverman AEC Ch. IV coefficients: the invariant differential has coefficient
   `+2*a*t^4`, so `log_E(t) = t + (2*a/5)*t^5 + (3*b/7)*t^7 + O(t^9)` and
   `F_5(a; t₁, t₂) = t₁ + t₂ - 2*a*t₁*t₂*(t₁^3 + 2*t₁^2*t₂ + 2*t₁*t₂^2 + t₂^3)`.)*
2. **Formal group axioms mod total degree ≥ 9 (hence ≥ 6) over any `[CommRing R]`:**
   - Exact commutativity, identity `F(t, 0) = t = F(0, t)`, odd-negation inverse `F(t, -t) = 0`,
     and graded associativity `F_5(F_5(s*t₁, s*t₂), s*t₃) ≡ F_5(s*t₁, F_5(s*t₂, s*t₃)) (mod s^9)`
     (and hence `mod s^6`), plus the degree-7 extension `F_7` including the `b`-term.
3. **Formal logarithm additivity mod total degree ≥ 9 (hence ≥ 6):**
   - Proved in division-free integer form `5*log_5(t) = 5*t + 2*a*t^5` and
     `35*log_7(t) = 35*t + 14*a*t^5 + 15*b*t^7` over any `[CommRing R]`, and in exact
     field form `log_5(t) = t + (2*a/5)*t^5` over any `[Field K]` with `(5 : K) ≠ 0`.
4. **Smart–Satoh–Araki kernel linearization over `[CommRing R]` with `p^2 = 0`:**
   - Exact addition `F(p*u, p*v) = p*(u + v)` and recursive scalar multiplication
     `[n](p*u) = p*(n*u)` for `F_5`, `F_7`, and any general formal group
     `F(x, y) = x + y + x*y*G(x, y)`, plus unit-inversion DLP recovery.
5. **Explicit `ZMod (p^2)` instantiation:**
   - Proves `(p : ZMod (p^2))^2 = 0`, the exact `p`-cancellation equivalence
     `p*x = p*y` in `ZMod (p^2)` ↔ `(x : ZMod p) = (y : ZMod p)`, and end-to-end
     Smart anomalous DLP extraction `(n : ZMod p) = ((v * uInv : ℕ) : ZMod p)`.
-/

namespace ECDLP.FormalGroupSmart

-- ============================================================================
-- Section 1: Local Curve Power Series w(t) and Invariant Differential ω/dt
-- ============================================================================

/-- Truncated formal power series `w(t) = t^3 + a*t^7 + b*t^9` for `E_{a,b} : y^2 = x^3 + a*x + b`. -/
def wTrunc {R : Type*} [CommRing R] (a b t : R) : R :=
  t ^ 3 + a * t ^ 7 + b * t ^ 9

/-- Exact local Weierstrass curve relation `w(t) ≡ t^3 + a*t*w(t)^2 + b*w(t)^3 (mod t^11)`. -/
theorem wTrunc_curve_mod_t11 {R : Type*} [CommRing R] (a b t : R) :
    ∃ Q : R,
      wTrunc a b t - (t ^ 3 + a * t * (wTrunc a b t) ^ 2 + b * (wTrunc a b t) ^ 3) =
        t ^ 11 * Q := by
  refine ⟨-3 * b ^ 2 * t ^ 4 - 3 * b ^ 3 * t ^ 10 - b ^ 4 * t ^ 16 -
    5 * a * b * t ^ 2 - 7 * a * b ^ 2 * t ^ 8 - 3 * a * b ^ 3 * t ^ 14 -
    2 * a ^ 2 - 5 * a ^ 2 * b * t ^ 6 - 3 * a ^ 2 * b ^ 2 * t ^ 12 -
    a ^ 3 * t ^ 4 - a ^ 3 * b * t ^ 10, ?_⟩
  unfold wTrunc
  ring

/-- Denominator `1 - 2*a*t*w(t) - 3*b*w(t)^2` of the invariant differential `ω = dx / (2y)`. -/
def omegaDenom {R : Type*} [CommRing R] (a b t : R) : R :=
  1 - 2 * a * t * wTrunc a b t - 3 * b * (wTrunc a b t) ^ 2

/-- Truncated invariant differential density `ω/dt ≡ 1 + 2*a*t^4 + 3*b*t^6 (mod t^8)`. -/
def omegaSeries {R : Type*} [CommRing R] (a b t : R) : R :=
  1 + 2 * a * t ^ 4 + 3 * b * t ^ 6

/-- Exact inverse identity `(1 - 2*a*t*w - 3*b*w^2) * (1 + 2*a*t^4 + 3*b*t^6) ≡ 1 (mod t^8)`. -/
theorem omegaDenom_mul_omegaSeries_mod_t8 {R : Type*} [CommRing R] (a b t : R) :
    ∃ Q : R, omegaDenom a b t * omegaSeries a b t - 1 = t ^ 8 * Q := by
  refine ⟨-15 * b ^ 2 * t ^ 4 - 21 * b ^ 3 * t ^ 10 - 9 * b ^ 4 * t ^ 16 -
    20 * a * b * t ^ 2 - 42 * a * b ^ 2 * t ^ 8 - 24 * a * b ^ 3 * t ^ 14 -
    6 * a ^ 2 - 25 * a ^ 2 * b * t ^ 6 - 21 * a ^ 2 * b ^ 2 * t ^ 12 -
    4 * a ^ 3 * t ^ 4 - 6 * a ^ 3 * b * t ^ 10, ?_⟩
  unfold omegaDenom omegaSeries wTrunc
  ring

-- ============================================================================
-- Section 2: Truncated Short-Weierstrass Formal Group Laws F_5 and F_7
-- ============================================================================

/-- Degree-5 homogeneous correction term of the short-Weierstrass formal group law. -/
def h5 {R : Type*} [CommRing R] (a t1 t2 : R) : R :=
  -2 * a * t1 * t2 * (t1 ^ 3 + 2 * t1 ^ 2 * t2 + 2 * t1 * t2 ^ 2 + t2 ^ 3)

/-- Degree-7 homogeneous correction term of the short-Weierstrass formal group law. -/
def h7 {R : Type*} [CommRing R] (b t1 t2 : R) : R :=
  -3 * b * t1 * t2 * (t1 ^ 5 + 3 * t1 ^ 4 * t2 + 5 * t1 ^ 3 * t2 ^ 2 +
    5 * t1 ^ 2 * t2 ^ 3 + 3 * t1 * t2 ^ 4 + t2 ^ 5)

/-- Short-Weierstrass formal group law truncated at degree 5 (exact modulo total degree ≥ 7). -/
def F5 {R : Type*} [CommRing R] (a t1 t2 : R) : R :=
  t1 + t2 + h5 a t1 t2

/-- Short-Weierstrass formal group law truncated at degree 7 (exact modulo total degree ≥ 9). -/
def F7 {R : Type*} [CommRing R] (a b t1 t2 : R) : R :=
  t1 + t2 + h5 a t1 t2 + h7 b t1 t2

theorem F5_comm {R : Type*} [CommRing R] (a t1 t2 : R) :
    F5 a t1 t2 = F5 a t2 t1 := by
  unfold F5 h5
  ring

theorem F5_zero_right {R : Type*} [CommRing R] (a t : R) :
    F5 a t 0 = t := by
  unfold F5 h5
  ring

theorem F5_zero_left {R : Type*} [CommRing R] (a t : R) :
    F5 a 0 t = t := by
  unfold F5 h5
  ring

theorem F5_neg_right {R : Type*} [CommRing R] (a t : R) :
    F5 a t (-t) = 0 := by
  unfold F5 h5
  ring

theorem F5_neg_left {R : Type*} [CommRing R] (a t : R) :
    F5 a (-t) t = 0 := by
  unfold F5 h5
  ring

theorem F7_comm {R : Type*} [CommRing R] (a b t1 t2 : R) :
    F7 a b t1 t2 = F7 a b t2 t1 := by
  unfold F7 h5 h7
  ring

theorem F7_zero_right {R : Type*} [CommRing R] (a b t : R) :
    F7 a b t 0 = t := by
  unfold F7 h5 h7
  ring

theorem F7_zero_left {R : Type*} [CommRing R] (a b t : R) :
    F7 a b 0 t = t := by
  unfold F7 h5 h7
  ring

theorem F7_neg_right {R : Type*} [CommRing R] (a b t : R) :
    F7 a b t (-t) = 0 := by
  unfold F7 h5 h7
  ring

theorem F7_neg_left {R : Type*} [CommRing R] (a b t : R) :
    F7 a b (-t) t = 0 := by
  unfold F7 h5 h7
  ring

/-- Exact 2-cocycle identity for `h5`:
`h5 a t1 t2 + h5 a (t1 + t2) t3 = h5 a t2 t3 + h5 a t1 (t2 + t3)`. -/
theorem h5_cocycle {R : Type*} [CommRing R] (a t1 t2 t3 : R) :
    h5 a t1 t2 + h5 a (t1 + t2) t3 = h5 a t2 t3 + h5 a t1 (t2 + t3) := by
  unfold h5
  ring

private theorem h5_scale {R : Type*} [CommRing R] (a s t1 t2 : R) :
    h5 a (s * t1) (s * t2) = s ^ 5 * h5 a t1 t2 := by
  unfold h5
  ring

private theorem h5_perturb_left {R : Type*} [CommRing R] (a s u v H : R) :
    ∃ Q : R, h5 a (s * u + s ^ 5 * H) (s * v) - s ^ 5 * h5 a u v = s ^ 9 * Q := by
  refine ⟨-2 * a * v * H * (4 * u ^ 3 + 6 * u ^ 2 * v + 4 * u * v ^ 2 + v ^ 3) -
    2 * a * v * H ^ 2 * s ^ 4 * (6 * u ^ 2 + 6 * u * v + 2 * v ^ 2) -
    2 * a * v * H ^ 3 * s ^ 8 * (4 * u + 2 * v) -
    2 * a * v * H ^ 4 * s ^ 12, ?_⟩
  unfold h5
  ring

private theorem h5_perturb_right {R : Type*} [CommRing R] (a s u v H : R) :
    ∃ Q : R, h5 a (s * u) (s * v + s ^ 5 * H) - s ^ 5 * h5 a u v = s ^ 9 * Q := by
  rcases h5_perturb_left a s v u H with ⟨Q, hQ⟩
  refine ⟨Q, ?_⟩
  have hsym1 : h5 a (s * u) (s * v + s ^ 5 * H) = h5 a (s * v + s ^ 5 * H) (s * u) := by
    unfold h5; ring
  have hsym2 : h5 a u v = h5 a v u := by unfold h5; ring
  rw [hsym1, hsym2]
  exact hQ

/-- **Graded Associativity of `F5` modulo total degree ≥ 9:**
`F5(F5(s*t1, s*t2), s*t3) - F5(s*t1, F5(s*t2, s*t3))` is divisible by `s^9`. -/
theorem F5_assoc_mod_deg9 {R : Type*} [CommRing R] (a s t1 t2 t3 : R) :
    ∃ Q : R,
      F5 a (F5 a (s * t1) (s * t2)) (s * t3) -
      F5 a (s * t1) (F5 a (s * t2) (s * t3)) = s ^ 9 * Q := by
  have hL : F5 a (s * t1) (s * t2) = s * (t1 + t2) + s ^ 5 * h5 a t1 t2 := by
    unfold F5; rw [h5_scale]; ring
  have hR : F5 a (s * t2) (s * t3) = s * (t2 + t3) + s ^ 5 * h5 a t2 t3 := by
    unfold F5; rw [h5_scale]; ring
  rcases h5_perturb_left a s (t1 + t2) t3 (h5 a t1 t2) with ⟨Q1, hQ1⟩
  rcases h5_perturb_right a s t1 (t2 + t3) (h5 a t2 t3) with ⟨Q2, hQ2⟩
  refine ⟨Q1 - Q2, ?_⟩
  have hc := h5_cocycle a t1 t2 t3
  unfold F5
  rw [show s * t1 + s * t2 + h5 a (s * t1) (s * t2) =
      s * (t1 + t2) + s ^ 5 * h5 a t1 t2 from hL]
  rw [show s * t2 + s * t3 + h5 a (s * t2) (s * t3) =
      s * (t2 + t3) + s ^ 5 * h5 a t2 t3 from hR]
  linear_combination hQ1 - hQ2 + s ^ 5 * hc

/-- **Graded Associativity of `F5` modulo total degree ≥ 6:**
Immediate corollary of `F5_assoc_mod_deg9`. -/
theorem F5_assoc_mod_deg6 {R : Type*} [CommRing R] (a s t1 t2 t3 : R) :
    ∃ Q : R,
      F5 a (F5 a (s * t1) (s * t2)) (s * t3) -
      F5 a (s * t1) (F5 a (s * t2) (s * t3)) = s ^ 6 * Q := by
  rcases F5_assoc_mod_deg9 a s t1 t2 t3 with ⟨Q, hQ⟩
  exact ⟨s ^ 3 * Q, by linear_combination hQ⟩

/-- Exact associativity of `F5` on any nilpotent ideal with `s^6 = 0`. -/
theorem F5_assoc_of_pow6_eq_zero {R : Type*} [CommRing R] (a s t1 t2 t3 : R)
    (hs6 : s ^ 6 = 0) :
    F5 a (F5 a (s * t1) (s * t2)) (s * t3) =
      F5 a (s * t1) (F5 a (s * t2) (s * t3)) := by
  rcases F5_assoc_mod_deg6 a s t1 t2 t3 with ⟨Q, hQ⟩
  rw [hs6, zero_mul] at hQ
  exact sub_eq_zero.mp hQ

-- ============================================================================
-- Section 3: Formal Logarithm Additivity modulo Total Degree ≥ 9 (hence ≥ 6)
-- ============================================================================

/-- Division-free cleared degree-5 formal logarithm `5 * log_E(t) = 5*t + 2*a*t^5`. -/
def log5Cleared {R : Type*} [CommRing R] (a t : R) : R :=
  5 * t + 2 * a * t ^ 5

/-- Division-free cleared degree-7 formal logarithm `35 * log_E(t) = 35*t + 14*a*t^5 + 15*b*t^7`. -/
def log7Cleared {R : Type*} [CommRing R] (a b t : R) : R :=
  35 * t + 14 * a * t ^ 5 + 15 * b * t ^ 7

/-- Field-valued degree-5 formal logarithm `log_E(t) = t + (2*a/5)*t^5`. -/
def log5 {K : Type*} [Field K] (a t : K) : K :=
  t + (2 * a / 5) * t ^ 5

/-- **Exact Degree-5 Formal Logarithm Additivity (Cleared CommRing Form, mod `s^9`):** -/
theorem log5Cleared_add_mod_deg9 {R : Type*} [CommRing R] (a s t1 t2 : R) :
    ∃ Q : R,
      log5Cleared a (F5 a (s * t1) (s * t2)) -
      (log5Cleared a (s * t1) + log5Cleared a (s * t2)) = s ^ 9 * Q := by
  have hF : F5 a (s * t1) (s * t2) = s * (t1 + t2) + s ^ 5 * h5 a t1 t2 := by
    unfold F5; rw [h5_scale]; ring
  let H := h5 a t1 t2
  let u := t1 + t2
  refine ⟨2 * a * (5 * u ^ 4 * H + 10 * u ^ 3 * H ^ 2 * s ^ 4 +
    10 * u ^ 2 * H ^ 3 * s ^ 8 + 5 * u * H ^ 4 * s ^ 12 + H ^ 5 * s ^ 16), ?_⟩
  rw [hF]
  unfold log5Cleared
  have hcancel : 5 * h5 a t1 t2 + 2 * a * ((t1 + t2) ^ 5 - t1 ^ 5 - t2 ^ 5) = 0 := by
    unfold h5; ring
  dsimp only [H, u]
  linear_combination s ^ 5 * hcancel

/-- **Exact Degree-5 Formal Logarithm Additivity (Cleared CommRing Form, mod `s^6`):** -/
theorem log5Cleared_add_mod_deg6 {R : Type*} [CommRing R] (a s t1 t2 : R) :
    ∃ Q : R,
      log5Cleared a (F5 a (s * t1) (s * t2)) -
      (log5Cleared a (s * t1) + log5Cleared a (s * t2)) = s ^ 6 * Q := by
  rcases log5Cleared_add_mod_deg9 a s t1 t2 with ⟨Q, hQ⟩
  exact ⟨s ^ 3 * Q, by linear_combination hQ⟩

/-- **Exact Degree-5 Formal Logarithm Additivity (Field Form with `char ≠ 5`, mod `s^9`):** -/
theorem log5_add_mod_deg9 {K : Type*} [Field K] (h5ne : (5 : K) ≠ 0) (a s t1 t2 : K) :
    ∃ Q : K,
      log5 a (F5 a (s * t1) (s * t2)) -
      (log5 a (s * t1) + log5 a (s * t2)) = s ^ 9 * Q := by
  rcases log5Cleared_add_mod_deg9 a s t1 t2 with ⟨Q, hQ⟩
  refine ⟨Q / 5, ?_⟩
  have hrel : ∀ t : K, log5 a t = log5Cleared a t / 5 := by
    intro t
    unfold log5 log5Cleared
    field_simp [h5ne]
  rw [hrel, hrel, hrel]
  field_simp [h5ne]
  exact hQ

/-- **Exact Degree-7 Formal Logarithm Additivity (Cleared CommRing Form, mod `s^9`):** -/
theorem log7Cleared_add_mod_deg9 {R : Type*} [CommRing R] (a b s t1 t2 : R) :
    ∃ Q : R,
      log7Cleared a b (F7 a b (s * t1) (s * t2)) -
      (log7Cleared a b (s * t1) + log7Cleared a b (s * t2)) = s ^ 9 * Q := by
  have hh7 : h7 b (s * t1) (s * t2) = s ^ 7 * h7 b t1 t2 := by unfold h7; ring
  have hF : F7 a b (s * t1) (s * t2) =
      s * (t1 + t2) + s ^ 5 * (h5 a t1 t2 + s ^ 2 * h7 b t1 t2) := by
    unfold F7; rw [h5_scale, hh7]; ring
  let u := t1 + t2
  let K := h5 a t1 t2 + s ^ 2 * h7 b t1 t2
  refine ⟨14 * a * (5 * u ^ 4 * K + 10 * u ^ 3 * K ^ 2 * s ^ 4 +
      10 * u ^ 2 * K ^ 3 * s ^ 8 + 5 * u * K ^ 4 * s ^ 12 + K ^ 5 * s ^ 16) +
    15 * b * (7 * u ^ 6 * K * s ^ 2 + 21 * u ^ 5 * K ^ 2 * s ^ 6 +
      35 * u ^ 4 * K ^ 3 * s ^ 10 + 35 * u ^ 3 * K ^ 4 * s ^ 14 +
      21 * u ^ 2 * K ^ 5 * s ^ 18 + 7 * u * K ^ 6 * s ^ 22 + K ^ 7 * s ^ 26), ?_⟩
  rw [hF]
  unfold log7Cleared
  have hc5 : 5 * h5 a t1 t2 + 2 * a * ((t1 + t2) ^ 5 - t1 ^ 5 - t2 ^ 5) = 0 := by
    unfold h5; ring
  have hc7 : 7 * h7 b t1 t2 + 3 * b * ((t1 + t2) ^ 7 - t1 ^ 7 - t2 ^ 7) = 0 := by
    unfold h7; ring
  dsimp only [u, K]
  linear_combination 7 * s ^ 5 * hc5 + 5 * s ^ 7 * hc7

-- ============================================================================
-- Section 4: Smart–Satoh–Araki Kernel Linearization over CommRing with p^2 = 0
-- ============================================================================

/-- Iterated formal scalar multiplication `[n]_F(t)` for any binary law `F`. -/
def formalMul {R : Type*} [CommRing R] (F : R → R → R) : ℕ → R → R
  | 0, _ => 0
  | n + 1, t => F (formalMul F n t) t

/-- General kernel linearization: ANY formal group law `F(x, y) = x + y + x*y*G(x, y)`
is strictly additive on `p * R` whenever `p^2 = 0`. -/
theorem general_formal_group_linear {R : Type*} [CommRing R] (G : R → R → R)
    {p : R} (hp2 : p ^ 2 = 0) (u v : R) :
    (p * u) + (p * v) + (p * u) * (p * v) * G (p * u) (p * v) = p * (u + v) := by
  have hmul : (p * u) * (p * v) = 0 := by
    calc (p * u) * (p * v) = p ^ 2 * (u * v) := by ring
      _ = 0 := by rw [hp2, zero_mul]
  rw [hmul, zero_mul, add_zero]
  ring

/-- Smart kernel linearization for `F5`: `F5 a (p*u) (p*v) = p*(u + v)` whenever `p^2 = 0`. -/
theorem F5_kernel_linear {R : Type*} [CommRing R] (a : R) {p : R} (hp2 : p ^ 2 = 0) (u v : R) :
    F5 a (p * u) (p * v) = p * (u + v) := by
  unfold F5 h5
  have hmul : (p * u) * (p * v) = 0 := by
    calc (p * u) * (p * v) = p ^ 2 * (u * v) := by ring
      _ = 0 := by rw [hp2, zero_mul]
  linear_combination
    -2 * a * ((p * u) ^ 3 + 2 * (p * u) ^ 2 * (p * v) + 2 * (p * u) * (p * v) ^ 2 + (p * v) ^ 3) * hmul

/-- Smart kernel linearization for `F7`: `F7 a b (p*u) (p*v) = p*(u + v)` whenever `p^2 = 0`. -/
theorem F7_kernel_linear {R : Type*} [CommRing R] (a b : R) {p : R} (hp2 : p ^ 2 = 0) (u v : R) :
    F7 a b (p * u) (p * v) = p * (u + v) := by
  unfold F7 h5 h7
  have hmul : (p * u) * (p * v) = 0 := by
    calc (p * u) * (p * v) = p ^ 2 * (u * v) := by ring
      _ = 0 := by rw [hp2, zero_mul]
  linear_combination
    (-2 * a * ((p * u) ^ 3 + 2 * (p * u) ^ 2 * (p * v) + 2 * (p * u) * (p * v) ^ 2 + (p * v) ^ 3) -
      3 * b * ((p * u) ^ 5 + 3 * (p * u) ^ 4 * (p * v) + 5 * (p * u) ^ 3 * (p * v) ^ 2 +
        5 * (p * u) ^ 2 * (p * v) ^ 3 + 3 * (p * u) * (p * v) ^ 4 + (p * v) ^ 5)) * hmul

/-- Iterated scalar multiplication on the kernel is strictly linear: `[n]_F(p*u) = p*(n*u)`. -/
theorem formalMul_kernel_linear {R : Type*} [CommRing R] (F : R → R → R) {p : R}
    (hF : ∀ x y : R, F (p * x) (p * y) = p * (x + y)) (n : ℕ) (u : R) :
    formalMul F n (p * u) = p * ((n : R) * u) := by
  induction n with
  | zero =>
    simp [formalMul]
  | succ k ih =>
    simp only [formalMul, ih, Nat.cast_succ]
    rw [hF ((k : R) * u) u]
    ring

theorem formalMul_F5_linear {R : Type*} [CommRing R] (a : R) {p : R} (hp2 : p ^ 2 = 0)
    (n : ℕ) (u : R) :
    formalMul (F5 a) n (p * u) = p * ((n : R) * u) :=
  formalMul_kernel_linear (F5 a) (F5_kernel_linear a hp2) n u

theorem formalMul_F7_linear {R : Type*} [CommRing R] (a b : R) {p : R} (hp2 : p ^ 2 = 0)
    (n : ℕ) (u : R) :
    formalMul (F7 a b) n (p * u) = p * ((n : R) * u) :=
  formalMul_kernel_linear (F7 a b) (F7_kernel_linear a b hp2) n u

/-- Abstract Smart–Satoh–Araki DLP extraction over any `[CommRing R]` with `p^2 = 0`:
if `[n](p*u) = p*v` and `u * uInv ≡ 1 (mod p)` (i.e. `u * uInv = 1 + p * k`),
then `p * n = p * (v * uInv)`. -/
theorem smart_dlp_extract {R : Type*} [CommRing R] (F : R → R → R) {p : R}
    (hp2 : p ^ 2 = 0)
    (hF : ∀ x y : R, F (p * x) (p * y) = p * (x + y))
    (n : ℕ) (u v uInv k : R)
    (hunit : u * uInv = 1 + p * k)
    (hQ : formalMul F n (p * u) = p * v) :
    p * (n : R) = p * (v * uInv) := by
  rw [formalMul_kernel_linear F hF n u] at hQ
  have h1 : p * ((n : R) * u) * uInv = p * v * uInv := congrArg (· * uInv) hQ
  calc p * (n : R) = p * (n : R) * (1 + p * k) - p ^ 2 * ((n : R) * k) := by ring
    _ = p * (n : R) * (u * uInv) - 0 := by rw [← hunit, hp2, zero_mul]
    _ = p * ((n : R) * u) * uInv := by ring
    _ = p * v * uInv := h1
    _ = p * (v * uInv) := by ring

-- ============================================================================
-- Section 5: Explicit Instantiation on ZMod (p^2)
-- ============================================================================

/-- In `ZMod (p^2)`, `(p : ZMod (p^2))^2 = 0`. -/
theorem zmod_p_sq_zero (p : ℕ) : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- Exact `p`-cancellation equivalence in `ZMod (p^2)`:
for `p > 0`, `p * x = p * y` in `ZMod (p^2)` iff `x = y` in `ZMod p`. -/
theorem zmod_p_sq_mul_eq_iff {p : ℕ} (hp : 0 < p) (x y : ℕ) :
    (p : ZMod (p ^ 2)) * (x : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) ↔
      (x : ZMod p) = (y : ZMod p) := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff, sq]
  simp only [Nat.ModEq, Nat.mul_mod_mul_left, mul_eq_mul_left_iff, Nat.ne_of_gt hp, or_false]

/-- Explicit `ZMod (p^2)` Smart kernel linearization for `F5`. -/
theorem smart_zmod_F5_linear (p : ℕ) (a u v : ZMod (p ^ 2)) :
    F5 a ((p : ZMod (p ^ 2)) * u) ((p : ZMod (p ^ 2)) * v) =
      (p : ZMod (p ^ 2)) * (u + v) :=
  F5_kernel_linear a (zmod_p_sq_zero p) u v

/-- Explicit `ZMod (p^2)` Smart scalar multiplication for `F5`. -/
theorem smart_zmod_F5_mul (p n : ℕ) (a u : ZMod (p ^ 2)) :
    formalMul (F5 a) n ((p : ZMod (p ^ 2)) * u) =
      (p : ZMod (p ^ 2)) * ((n : ZMod (p ^ 2)) * u) :=
  formalMul_F5_linear a (zmod_p_sq_zero p) n u

/-- Explicit `ZMod (p^2)` Smart scalar multiplication for `F7`. -/
theorem smart_zmod_F7_mul (p n : ℕ) (a b u : ZMod (p ^ 2)) :
    formalMul (F7 a b) n ((p : ZMod (p ^ 2)) * u) =
      (p : ZMod (p ^ 2)) * ((n : ZMod (p ^ 2)) * u) :=
  formalMul_F7_linear a b (zmod_p_sq_zero p) n u

/-- **End-to-End Smart–Satoh–Araki Anomalous DLP Recovery in `ZMod (p^2)`:**
If `p > 0`, `[n]_{F_7}(p*u) = p*v` in `ZMod (p^2)`, and `u * uInv = 1` in `ZMod p`,
then `(n : ZMod p) = ((v * uInv : ℕ) : ZMod p)`. -/
theorem smart_zmod_dlp_recovery {p : ℕ} (hp : 0 < p) (a b : ZMod (p ^ 2))
    (n u v uInv : ℕ)
    (hunit : (u : ZMod p) * (uInv : ZMod p) = 1)
    (hQ : formalMul (F7 a b) n ((p : ZMod (p ^ 2)) * (u : ZMod (p ^ 2))) =
            (p : ZMod (p ^ 2)) * (v : ZMod (p ^ 2))) :
    (n : ZMod p) = ((v * uInv : ℕ) : ZMod p) := by
  rw [smart_zmod_F7_mul] at hQ
  have hmul : (p : ZMod (p ^ 2)) * ((n * u : ℕ) : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * (v : ZMod (p ^ 2)) := by
    simpa [Nat.cast_mul] using hQ
  have hmodp : ((n * u : ℕ) : ZMod p) = (v : ZMod p) :=
    (zmod_p_sq_mul_eq_iff hp (n * u) v).mp hmul
  rw [Nat.cast_mul] at hmodp ⊢
  calc (n : ZMod p) = (n : ZMod p) * ((u : ZMod p) * (uInv : ZMod p)) := by rw [hunit, mul_one]
    _ = ((n : ZMod p) * (u : ZMod p)) * (uInv : ZMod p) := by ring
    _ = (v : ZMod p) * (uInv : ZMod p) := by rw [hmodp]

end ECDLP.FormalGroupSmart
