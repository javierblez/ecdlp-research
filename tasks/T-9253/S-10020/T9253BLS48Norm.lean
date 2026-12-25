import Mathlib.Tactic

namespace ECDLP.R419J0

/-!
# BLS48 `D = -3` CM Norm, Cofactor, and `u ≡ 1 (mod 3)` Integrality (`ECDLP.R419J0.H1`)

For the Barreto–Lynn–Scott embedding-degree `k = 48` (`j = 0`, `D = -3`)
pairing-friendly family:
- `r(u) = Φ₄₈(u) = u¹⁶ - u⁸ + 1`
- `t(u) = u + 1`
- `p₃(u) = 3 p(u) = (u - 1)² (u¹⁶ - u⁸ + 1) + 3 u`
- `y₃(u) = 3 y(u) = (u - 1)(2 u⁸ - 1)`

We machine-check:
1. Over an arbitrary `[CommRing R]`:
   - `4 p₃(u) - 3 t(u)² = ((u - 1)(2 u⁸ - 1))²`
   - `p₃(u) + 3 - 3 t(u) = (u - 1)² r(u)`
2. Over `ℤ`:
   - `r(u) % 3 = 1` (and `∃ q : ℤ, r(u) = 3 * q + 1`) for all `u : ℤ`
   - `3 ∣ p₃(3 k + 1)` for all `k : ℤ`
   - Exact integer CM norm `4 p(3 k + 1) - t(3 k + 1)² = 3 y(3 k + 1)²`
     and cofactor `p(3 k + 1) + 1 - t(3 k + 1) = (3 k²) r(3 k + 1)`.
-/

/-- BLS48 subgroup order polynomial `r(u) = Φ₄₈(u) = u¹⁶ - u⁸ + 1`. -/
def bls48R {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 16 - u ^ 8 + 1

/-- BLS48 Frobenius trace polynomial `t(u) = u + 1`. -/
def bls48T {R : Type*} [CommRing R] (u : R) : R :=
  u + 1

/-- BLS48 scaled prime characteristic `p₃(u) = 3 p(u) = (u - 1)² r(u) + 3 u`. -/
def bls48P3 {R : Type*} [CommRing R] (u : R) : R :=
  (u - 1) ^ 2 * bls48R u + 3 * u

/-- BLS48 scaled CM `y`-coordinate `y₃(u) = (u - 1)(2 u⁸ - 1)`. -/
def bls48Y3 {R : Type*} [CommRing R] (u : R) : R :=
  (u - 1) * (2 * u ^ 8 - 1)

/-- BLS48 `D = -3` CM norm equation over any `[CommRing R]`:
    `4 p₃(u) - 3 t(u)² = ((u - 1)(2 u⁸ - 1))²`. -/
theorem bls48_cm_norm {R : Type*} [CommRing R] (u : R) :
    4 * bls48P3 u - 3 * bls48T u ^ 2 = ((u - 1) * (2 * u ^ 8 - 1)) ^ 2 := by
  unfold bls48P3 bls48R bls48T
  ring

/-- BLS48 cofactor factorization over any `[CommRing R]`:
    `p₃(u) + 3 - 3 t(u) = (u - 1)² r(u)`. -/
theorem bls48_cofactor {R : Type*} [CommRing R] (u : R) :
    bls48P3 u + 3 - 3 * bls48T u = (u - 1) ^ 2 * bls48R u := by
  unfold bls48P3 bls48T
  ring

/-- For every integer `u : ℤ`, `r(u) = u¹⁶ - u⁸ + 1` leaves remainder `1` mod `3`. -/
theorem bls48_r_mod3_eq_one (u : ℤ) : bls48R u % 3 = 1 := by
  unfold bls48R
  have hdiv : u = 3 * (u / 3) + u % 3 := by omega
  have hcases : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hu : u = 3 * (u / 3) := by omega
    rw [hu]
    have hfac : (3 * (u / 3)) ^ 16 - (3 * (u / 3)) ^ 8 + 1 =
        3 * (14348907 * (u / 3) ^ 16 - 2187 * (u / 3) ^ 8) + 1 := by ring
    rw [hfac]
    omega
  · have hu : u = 3 * (u / 3) + 1 := by omega
    rw [hu]
    set q : ℤ := u / 3
    have hfac : (3 * q + 1) ^ 16 - (3 * q + 1) ^ 8 + 1 =
        3 * ((3 * q + 1) ^ 8 * (3 * q + 2) * q *
          ((3 * q + 1) ^ 6 + (3 * q + 1) ^ 4 + (3 * q + 1) ^ 2 + 1)) + 1 := by ring
    rw [hfac]
    omega
  · have hu : u = 3 * (u / 3) + 2 := by omega
    rw [hu]
    set q : ℤ := u / 3
    have hfac : (3 * q + 2) ^ 16 - (3 * q + 2) ^ 8 + 1 =
        3 * ((3 * q + 2) ^ 8 * (3 * q + 1) * (q + 1) *
          ((3 * q + 2) ^ 6 + (3 * q + 2) ^ 4 + (3 * q + 2) ^ 2 + 1)) + 1 := by ring
    rw [hfac]
    omega

/-- Explicit quotient form of `r(u) ≡ 1 (mod 3)` for all `u : ℤ`. -/
theorem bls48_r_mod3_exists (u : ℤ) : ∃ q : ℤ, bls48R u = 3 * q + 1 := by
  have h := bls48_r_mod3_eq_one u
  exact ⟨bls48R u / 3, by omega⟩

/-- Integrality of `p(u) = p₃(u) / 3` for `u = 3 k + 1`: `3 ∣ p₃(3 k + 1)` for all `k : ℤ`. -/
theorem bls48_p3_div3 (k : ℤ) : (3 : ℤ) ∣ bls48P3 (3 * k + 1) := by
  refine ⟨3 * k ^ 2 * bls48R (3 * k + 1) + 3 * k + 1, ?_⟩
  unfold bls48P3 bls48R
  ring

/-- Exact integer `p(3 k + 1)` and `y(3 k + 1)` satisfy `4 p - t² = 3 y²` and
    `p + 1 - t = 3 k² r(3 k + 1)` for all `k : ℤ`. -/
theorem bls48_int_norm_and_cofactor (k : ℤ) :
    let u := 3 * k + 1
    let p := 3 * k ^ 2 * bls48R u + 3 * k + 1
    let y := k * (2 * u ^ 8 - 1)
    4 * p - bls48T u ^ 2 = 3 * y ^ 2
      ∧ p + 1 - bls48T u = 3 * k ^ 2 * bls48R u := by
  dsimp only
  constructor
  · unfold bls48R bls48T
    ring
  · unfold bls48T
    ring

/-- Bundled milestone theorem `ECDLP.R419J0.H1`: universal `[CommRing R]` CM norm and
    cofactor identities plus `ℤ` mod-3 congruence `r(u) % 3 = 1` and `3 ∣ p₃(3 k + 1)`. -/
theorem ecdlp_r419j0_h1 {R : Type*} [CommRing R] (u : R) (uz k : ℤ) :
    4 * bls48P3 u - 3 * bls48T u ^ 2 = ((u - 1) * (2 * u ^ 8 - 1)) ^ 2
      ∧ bls48P3 u + 3 - 3 * bls48T u = (u - 1) ^ 2 * bls48R u
      ∧ bls48R uz % 3 = 1
      ∧ (3 : ℤ) ∣ bls48P3 (3 * k + 1) := by
  exact ⟨bls48_cm_norm u, bls48_cofactor u, bls48_r_mod3_eq_one uz, bls48_p3_div3 k⟩

end ECDLP.R419J0
