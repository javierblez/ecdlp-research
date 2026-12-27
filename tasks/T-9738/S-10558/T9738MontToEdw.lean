import Mathlib.Tactic

/-!
# T-9738 (Wave R1082 Step 2): Exact Two-Sided Inverse and Backward Soundness of `Ψ : M_{A,B} → E_{a,d}`

Standalone zero-sorry Lean 4 formalization in `namespace R1082` proving `H2` over any
`{K : Type*} [Field K]` under the non-degeneracy hypotheses `(2 : K) ≠ 0`, `a - d ≠ 0`,
`1 - y ≠ 0`, `1 + y ≠ 0`, `x ≠ 0`, `u ≠ 0`, `u + 1 ≠ 0`, `v ≠ 0`:
1. `montToEdwX (edwToMontU y) (edwToMontV x y) = x` and `montToEdwY (edwToMontU y) = y`,
2. `edwToMontU (montToEdwY u) = u` and `edwToMontV (montToEdwX u v) (montToEdwY u) = v`,
3. `OnMont (montA a d) (montB a d) u v → OnEdw a d (montToEdwX u v) (montToEdwY u)`,
together with a purely constructive `CommRing` cleared-denominator backward identity, exact
rational residual, `iff` correspondence, injectivity of `Ψ`, and `1 - montToEdwY u = 2 / (u + 1)`.
-/

namespace R1082

/-- Twisted Edwards curve predicate `E_{a,d} : a * x^2 + y^2 = 1 + d * x^2 * y^2`. -/
def OnEdw {K : Type*} [Field K] (a d x y : K) : Prop :=
  a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Montgomery curve predicate `M_{A,B} : B * v^2 = u^3 + A * u^2 + u`. -/
def OnMont {K : Type*} [Field K] (A B u v : K) : Prop :=
  B * v ^ 2 = u ^ 3 + A * u ^ 2 + u

/-- Montgomery parameter `A = 2 * (a + d) / (a - d)`. -/
def montA {K : Type*} [Field K] (a d : K) : K :=
  2 * (a + d) / (a - d)

/-- Montgomery parameter `B = 4 / (a - d)`. -/
def montB {K : Type*} [Field K] (a d : K) : K :=
  4 / (a - d)

/-- Forward map `u`-coordinate `u = (1 + y) / (1 - y)`. -/
def edwToMontU {K : Type*} [Field K] (y : K) : K :=
  (1 + y) / (1 - y)

/-- Forward map `v`-coordinate `v = (1 + y) / ((1 - y) * x)`. -/
def edwToMontV {K : Type*} [Field K] (x y : K) : K :=
  (1 + y) / ((1 - y) * x)

/-- Inverse map `x`-coordinate `x = u / v`. -/
def montToEdwX {K : Type*} [Field K] (u v : K) : K :=
  u / v

/-- Inverse map `y`-coordinate `y = (u - 1) / (u + 1)`. -/
def montToEdwY {K : Type*} [Field K] (u : K) : K :=
  (u - 1) / (u + 1)

/-- Target contract `R1082.H2`: all four two-sided inverse equations and backward soundness. -/
def H2 (K : Type*) [Field K] : Prop :=
  ∀ (a d x y u v : K),
    (2 : K) ≠ 0 → a - d ≠ 0 → 1 - y ≠ 0 → 1 + y ≠ 0 →
    x ≠ 0 → u ≠ 0 → u + 1 ≠ 0 → v ≠ 0 →
    montToEdwX (edwToMontU y) (edwToMontV x y) = x ∧
    montToEdwY (edwToMontU y) = y ∧
    edwToMontU (montToEdwY u) = u ∧
    edwToMontV (montToEdwX u v) (montToEdwY u) = v ∧
    (OnMont (montA a d) (montB a d) u v → OnEdw a d (montToEdwX u v) (montToEdwY u))

/-- Purely constructive `[CommRing R]` cleared-denominator backward polynomial identity. -/
theorem montToEdw_cleared_ring {R : Type*} [CommRing R] (a d u v : R) :
    (a * u ^ 2 * (u + 1) ^ 2 + v ^ 2 * (u - 1) ^ 2) -
      (v ^ 2 * (u + 1) ^ 2 + d * u ^ 2 * (u - 1) ^ 2) =
    u * ((a - d) * u ^ 3 + 2 * (a + d) * u ^ 2 + (a - d) * u - 4 * v ^ 2) := by
  ring

/-- Exact rational residual identity for the backward map `Ψ : M_{A,B} → E_{a,d}`. -/
theorem montToEdw_diff {K : Type*} [Field K] {a d u v : K}
    (had : a - d ≠ 0) (hu1 : u + 1 ≠ 0) (hv : v ≠ 0) :
    (a * (montToEdwX u v) ^ 2 + (montToEdwY u) ^ 2) -
      (1 + d * (montToEdwX u v) ^ 2 * (montToEdwY u) ^ 2) =
    u * (a - d) * ((u ^ 3 + montA a d * u ^ 2 + u) - montB a d * v ^ 2) /
      (v ^ 2 * (u + 1) ^ 2) := by
  unfold montToEdwX montToEdwY montA montB
  field_simp [had, hu1, hv]
  ring

/-- Backward curve soundness `OnMont → OnEdw` (holds in all characteristics!). -/
theorem montToEdw_sound {K : Type*} [Field K] {a d u v : K}
    (had : a - d ≠ 0) (hu1 : u + 1 ≠ 0) (hv : v ≠ 0)
    (hon : OnMont (montA a d) (montB a d) u v) :
    OnEdw a d (montToEdwX u v) (montToEdwY u) := by
  unfold OnMont at hon
  unfold OnEdw
  have hdiff := montToEdw_diff (a := a) (d := d) (u := u) (v := v) had hu1 hv
  have hzero : (u ^ 3 + montA a d * u ^ 2 + u) - montB a d * v ^ 2 = 0 := by
    linear_combination -hon
  rw [hzero, mul_zero, zero_div] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Exact biconditional `OnMont ↔ OnEdw` for `u ≠ 0`, `a - d ≠ 0`, `u + 1 ≠ 0`, `v ≠ 0`. -/
theorem montToEdw_iff {K : Type*} [Field K] {a d u v : K}
    (had : a - d ≠ 0) (hu : u ≠ 0) (hu1 : u + 1 ≠ 0) (hv : v ≠ 0) :
    OnMont (montA a d) (montB a d) u v ↔ OnEdw a d (montToEdwX u v) (montToEdwY u) := by
  constructor
  · exact montToEdw_sound had hu1 hv
  · intro hon
    unfold OnEdw at hon
    unfold OnMont
    have hdiff := montToEdw_diff (a := a) (d := d) (u := u) (v := v) had hu1 hv
    have hzero : (a * (montToEdwX u v) ^ 2 + (montToEdwY u) ^ 2) -
        (1 + d * (montToEdwX u v) ^ 2 * (montToEdwY u) ^ 2) = 0 := sub_eq_zero.mpr hon
    rw [hzero] at hdiff
    have hden : v ^ 2 * (u + 1) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hv) (pow_ne_zero 2 hu1)
    have hnum : u * (a - d) * ((u ^ 3 + montA a d * u ^ 2 + u) - montB a d * v ^ 2) = 0 :=
      (div_eq_zero_iff.mp hdiff.symm).resolve_right hden
    have hpref : u * (a - d) ≠ 0 := mul_ne_zero hu had
    have hcurve : (u ^ 3 + montA a d * u ^ 2 + u) - montB a d * v ^ 2 = 0 :=
      (mul_eq_zero.mp hnum).resolve_left hpref
    linear_combination -hcurve

/-- Left inverse on `x`: `montToEdwX (edwToMontU y) (edwToMontV x y) = x`. -/
theorem montToEdwX_edwToMont {K : Type*} [Field K] {x y : K}
    (hy : 1 - y ≠ 0) (hy1 : 1 + y ≠ 0) (hx : x ≠ 0) :
    montToEdwX (edwToMontU y) (edwToMontV x y) = x := by
  unfold montToEdwX edwToMontU edwToMontV
  field_simp [hy, hy1, hx]

/-- Left inverse on `y`: `montToEdwY (edwToMontU y) = y`. -/
theorem montToEdwY_edwToMont {K : Type*} [Field K] {y : K}
    (h2 : (2 : K) ≠ 0) (hy : 1 - y ≠ 0) :
    montToEdwY (edwToMontU y) = y := by
  unfold montToEdwY edwToMontU
  have hden_eq : (1 + y) / (1 - y) + 1 = 2 / (1 - y) := by
    field_simp [hy]
    ring
  have hden_ne : (1 + y) / (1 - y) + 1 ≠ 0 := by
    rw [hden_eq]
    exact div_ne_zero h2 hy
  rw [div_eq_iff hden_ne]
  field_simp [hy]
  ring

/-- Right inverse on `u`: `edwToMontU (montToEdwY u) = u`. -/
theorem edwToMontU_montToEdw {K : Type*} [Field K] {u : K}
    (h2 : (2 : K) ≠ 0) (hu1 : u + 1 ≠ 0) :
    edwToMontU (montToEdwY u) = u := by
  unfold edwToMontU montToEdwY
  have hden_eq : 1 - (u - 1) / (u + 1) = 2 / (u + 1) := by
    field_simp [hu1]
    ring
  have hden_ne : 1 - (u - 1) / (u + 1) ≠ 0 := by
    rw [hden_eq]
    exact div_ne_zero h2 hu1
  rw [div_eq_iff hden_ne]
  field_simp [hu1]
  ring

/-- Right inverse on `v`: `edwToMontV (montToEdwX u v) (montToEdwY u) = v`. -/
theorem edwToMontV_montToEdw {K : Type*} [Field K] {u v : K}
    (h2 : (2 : K) ≠ 0) (hu : u ≠ 0) (hu1 : u + 1 ≠ 0) (hv : v ≠ 0) :
    edwToMontV (montToEdwX u v) (montToEdwY u) = v := by
  unfold edwToMontV montToEdwX montToEdwY
  have h1m_eq : 1 - (u - 1) / (u + 1) = 2 / (u + 1) := by
    field_simp [hu1]
    ring
  have h1m_ne : 1 - (u - 1) / (u + 1) ≠ 0 := by
    rw [h1m_eq]
    exact div_ne_zero h2 hu1
  have hden_ne : (1 - (u - 1) / (u + 1)) * (u / v) ≠ 0 :=
    mul_ne_zero h1m_ne (div_ne_zero hu hv)
  rw [div_eq_iff hden_ne]
  field_simp [hu1, hu, hv]
  ring

/-- Exact Wave R1082 Step 2 target theorem over any `[Field K]`. -/
theorem h2_proof {K : Type*} [Field K] : R1082.H2 K := by
  intro a d x y u v h2 had hy hy1 hx hu hu1 hv
  exact ⟨montToEdwX_edwToMont hy hy1 hx,
         montToEdwY_edwToMont h2 hy,
         edwToMontU_montToEdw h2 hu1,
         edwToMontV_montToEdw h2 hu hu1 hv,
         montToEdw_sound had hu1 hv⟩

/-- Injectivity of `Ψ` on its non-degenerate domain (`2 ≠ 0, u_i ≠ 0, u_i + 1 ≠ 0, v_i ≠ 0`). -/
theorem montToEdw_injective {K : Type*} [Field K] {u1 v1 u2 v2 : K}
    (h2 : (2 : K) ≠ 0) (hu1 : u1 ≠ 0) (hu1p : u1 + 1 ≠ 0) (hv1 : v1 ≠ 0)
    (hu2 : u2 ≠ 0) (hu2p : u2 + 1 ≠ 0) (hv2 : v2 ≠ 0)
    (hx : montToEdwX u1 v1 = montToEdwX u2 v2)
    (hy : montToEdwY u1 = montToEdwY u2) :
    u1 = u2 ∧ v1 = v2 := by
  constructor
  · calc u1 = edwToMontU (montToEdwY u1) := (edwToMontU_montToEdw h2 hu1p).symm
      _ = edwToMontU (montToEdwY u2) := by rw [hy]
      _ = u2 := edwToMontU_montToEdw h2 hu2p
  · calc v1 = edwToMontV (montToEdwX u1 v1) (montToEdwY u1) :=
          (edwToMontV_montToEdw h2 hu1 hu1p hv1).symm
      _ = edwToMontV (montToEdwX u2 v2) (montToEdwY u2) := by rw [hx, hy]
      _ = v2 := edwToMontV_montToEdw h2 hu2 hu2p hv2

/-- Denominator identity `1 - montToEdwY u = 2 / (u + 1)`. -/
theorem montToEdwY_one_sub {K : Type*} [Field K] {u : K} (hu1 : u + 1 ≠ 0) :
    1 - montToEdwY u = 2 / (u + 1) := by
  unfold montToEdwY
  field_simp [hu1]
  ring

end R1082
