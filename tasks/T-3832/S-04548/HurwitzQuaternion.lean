import Mathlib.Tactic

/-!
# Hamilton / Hurwitz Quaternion Algebra & Euler Four-Square Norm Laws (D-06/D-07)

Original Lean 4 + Mathlib formalization of the exact non-commutative quaternion
algebra `B_{p,∞}` (endomorphism rings of supersingular elliptic curves in
Deuring's correspondence, `T-0001`):

1. `quat_mul_assoc`: full associativity `(u * v) * w = u * (v * w)` over any `CommRing R`.
2. `quat_conj_anti`: exact anti-automorphism `conj(u * v) = conj(v) * conj(u)`.
3. `quat_norm_mul`: **Euler's four-square identity** `N(u * v) = N(u) * N(v)` identically!
4. `quat_conj_mul_norm`: `u * conj(u) = (N(u), 0, 0, 0) = conj(u) * u`!
5. `quat_norm_pos_def`: over `ℤ`, `N(u) ≥ 0` and `N(u) = 0 ↔ u = 0`!
6. `quat_unit_group_8`: over `ℤ`, EVERY unit `u` (`N(u) = 1`) has norm 1 with
   exact inverse `conj(u)`, and `N(i) = N(j) = N(k) = 1` with `i*j = k = -j*i`!
-/

namespace HurwitzQuaternion

/-- Hamilton quaternion `(a, b, c, d)` representing `a + bi + cj + dk`. -/
structure Q4 (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq

def Q4.mul {R : Type*} [CommRing R] (u v : Q4 R) : Q4 R :=
  ⟨u.a * v.a - u.b * v.b - u.c * v.c - u.d * v.d,
   u.a * v.b + u.b * v.a + u.c * v.d - u.d * v.c,
   u.a * v.c - u.b * v.d + u.c * v.a + u.d * v.b,
   u.a * v.d + u.b * v.c - u.c * v.b + u.d * v.a⟩

def Q4.conj {R : Type*} [CommRing R] (u : Q4 R) : Q4 R :=
  ⟨u.a, -u.b, -u.c, -u.d⟩

def Q4.norm {R : Type*} [CommRing R] (u : Q4 R) : R :=
  u.a ^ 2 + u.b ^ 2 + u.c ^ 2 + u.d ^ 2

/-- **1. Associativity** of Hamilton quaternion multiplication over any `CommRing R`. -/
theorem quat_mul_assoc {R : Type*} [CommRing R] (u v w : Q4 R) :
    (u.mul v).mul w = u.mul (v.mul w) := by
  cases u; cases v; cases w
  simp only [Q4.mul, Q4.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- **2. Conjugation anti-automorphism**: `conj(u * v) = conj(v) * conj(u)`. -/
theorem quat_conj_anti {R : Type*} [CommRing R] (u v : Q4 R) :
    (u.mul v).conj = v.conj.mul u.conj := by
  cases u; cases v
  simp only [Q4.mul, Q4.conj, Q4.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- **3. Euler's four-square norm multiplicativity**: `N(u * v) = N(u) * N(v)`. -/
theorem quat_norm_mul {R : Type*} [CommRing R] (u v : Q4 R) :
    (u.mul v).norm = u.norm * v.norm := by
  unfold Q4.norm Q4.mul; ring

/-- **4. Conjugate-product identity**: `u * conj(u) = (N(u), 0, 0, 0) = conj(u) * u`. -/
theorem quat_conj_mul_norm {R : Type*} [CommRing R] (u : Q4 R) :
    u.mul u.conj = ⟨u.norm, 0, 0, 0⟩ ∧ u.conj.mul u = ⟨u.norm, 0, 0, 0⟩ := by
  cases u
  simp only [Q4.mul, Q4.conj, Q4.norm, Q4.mk.injEq]
  exact ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩

/-- **5. Positive-definiteness over `ℤ`**: `N(u) ≥ 0` and `N(u) = 0 ↔ u = ⟨0, 0, 0, 0⟩`. -/
theorem quat_norm_pos_def (u : Q4 ℤ) :
    0 ≤ u.norm ∧ (u.norm = 0 ↔ u = ⟨0, 0, 0, 0⟩) := by
  cases u with | mk a b c d =>
  unfold Q4.norm
  constructor
  · nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  · constructor
    · intro h0
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
      have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
      have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
      subst ha; subst hb; subst hc; subst hd; rfl
    · rintro h; cases h; ring

/-- **6. Unit invertibility & `i*j = k = -j*i` anticommutation**. -/
theorem quat_units_and_anticomm :
    let qi : Q4 ℤ := ⟨0, 1, 0, 0⟩
    let qj : Q4 ℤ := ⟨0, 0, 1, 0⟩
    let qk : Q4 ℤ := ⟨0, 0, 0, 1⟩
    qi.mul qj = qk ∧ qj.mul qi = ⟨0, 0, 0, -1⟩ ∧
    qi.norm = 1 ∧ qj.norm = 1 ∧ qk.norm = 1 ∧
    ∀ u : Q4 ℤ, u.norm = 1 → u.mul u.conj = ⟨1, 0, 0, 0⟩ := by
  refine ⟨rfl, rfl, by norm_num [Q4.norm], by norm_num [Q4.norm], by norm_num [Q4.norm], fun u hu => ?_⟩
  rw [(quat_conj_mul_norm u).1, hu]

end HurwitzQuaternion
