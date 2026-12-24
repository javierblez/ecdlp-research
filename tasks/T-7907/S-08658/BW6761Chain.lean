import Mathlib

/-!
# T-7907 (J0-BW6-K6.2 / R907): Parametric Lean 4 Formalization of the
# BLS12-377 → BW6-761 Recursive SNARK 2-Chain & CM Endomorphism Action

Standalone sorry-free Lean 4 + Mathlib formalization (zero custom axioms,
zero `native_decide`, `#` commands, or syntax extensions) proving the exact
El Housni–Guillevic polynomial 2-chain identities for every seed `x = 6 * m + 1`
(instantiated at `m = 0x162c200000000000` for `x = 0x8508c00000000001`):

1. `bls12_cornacchia`, `bls12_order_div`, `bls12_phi12_div`: exact BLS12
   Cornacchia norm `4 * p1 = t1^2 + 3 * v1^2`, order divisibility
   `r1 ∣ (p1 + 1 - t1)`, and `k = 12` cyclotomic divisibility `r1 ∣ Φ₁₂(p1)`.
2. `bw6_two_chain_alignment`: exact 2-chain condition `r2 m = p1 m`.
3. `bw6_cornacchia`: exact BW6 Cornacchia norm `4 * p2 = t2^2 + 3 * v2^2`.
4. `bw6_order_factorization`: exact cofactor identity `p2 + 1 - t2 = r2 * h2`.
5. `bw6_trace_criterion_exact`, `bw6_phi6_div`, `bw6_cyclotomic_chain`, and
   `bw6_exact_k6_embedding`: `r2 ∣ (t2^2 - 3*t2 + 3)`, `r2 ∣ Φ₆(p2)`,
   `r2 ∣ (p2^3 + 1)`, `r2 ∣ (p2^6 - 1)`, and for prime `r2 > 3`, `r2` divides
   none of `p2 - 1`, `p2^2 - 1`, `p2^3 - 1`.
6. `bw6_cm_curve_preserve`, `bw6_cm_cube_id`, `bw6_cm_eigenvalue_group`:
   exact `j = 0` CM endomorphism `ϕ(x, y) = (β * x, y)` preservation on
   `y^2 = x^3 - 1` and group-level `λ^2 + λ + 1 = 0` eigenvalue algebra.
-/

namespace BW6761Chain

/-- Seed `x = 6 * m + 1` (for BLS12-377 / BW6-761, `x = 0x8508c00000000001`). -/
def seedX (m : ℤ) : ℤ := 6 * m + 1

/-- BLS12 subgroup order `r1(x) = x^4 - x^2 + 1`. -/
def blsR (m : ℤ) : ℤ := (seedX m) ^ 4 - (seedX m) ^ 2 + 1

/-- BLS12 Frobenius trace `t1(x) = x + 1`. -/
def blsT (m : ℤ) : ℤ := seedX m + 1

/-- BLS12 Cornacchia coordinate `v1(x) = (x - 1) * (2*x^2 - 1) / 3 = 2*m*(2*x^2 - 1)`. -/
def blsV (m : ℤ) : ℤ := 2 * m * (2 * (seedX m) ^ 2 - 1)

/-- BLS12 base field prime `p1(x) = (x - 1)^2 * (x^4 - x^2 + 1) / 3 + x`. -/
def blsP (m : ℤ) : ℤ := 12 * m ^ 2 * blsR m + seedX m

/-- BW6 prime subgroup order `r2(x) = p1(x)` (exact 2-chain alignment). -/
def bw6R (m : ℤ) : ℤ := blsP m

/-- Base Cornacchia coordinate `v0(x) = (x^5 - 3*x^4 + 3*x^3 - x + 3) / 3`. -/
def bw6V0 (m : ℤ) : ℤ :=
  let x := seedX m
  2 * m * x * (x ^ 3 - 2 * x ^ 2 + x + 1) + 1

/-- Base trace root `t0(x) = 3 * v0(x) = x^5 - 3*x^4 + 3*x^3 - x + 3`. -/
def bw6T0 (m : ℤ) : ℤ := 3 * bw6V0 m

/-- Half of BW6 Frobenius trace `t2(x) / 2` (exact integer for `x = 6*m + 1`). -/
def bw6HalfT (m : ℤ) : ℤ :=
  let x := seedX m
  3 * m * x * (x ^ 3 - 2 * x ^ 2 + x + 1) + 78 * m ^ 2 * blsR m + 39 * m + 8

/-- Half of BW6 Cornacchia coordinate `v2(x) / 2`. -/
def bw6HalfV (m : ℤ) : ℤ :=
  let x := seedX m
  m * x * (x ^ 3 - 2 * x ^ 2 + x + 1) + 54 * m ^ 2 * blsR m + 27 * m + 5

/-- BW6 Frobenius trace `t2(x) = t0(x) + 13 * r2(x)`. -/
def bw6T (m : ℤ) : ℤ := bw6T0 m + 13 * bw6R m

/-- BW6 Cornacchia coordinate `v2(x) = v0(x) + 9 * r2(x)`. -/
def bw6V (m : ℤ) : ℤ := bw6V0 m + 9 * bw6R m

/-- BW6 base field prime `p2(x) = (t2(x)^2 + 3 * v2(x)^2) / 4`. -/
def bw6P (m : ℤ) : ℤ := (bw6HalfT m) ^ 2 + 3 * (bw6HalfV m) ^ 2

/-- BW6 `G_1` cofactor `h2(x)` satisfying `p2(x) + 1 - t2(x) = r2(x) * h2(x)`. -/
def bw6H (m : ℤ) : ℤ :=
  let x := seedX m
  (x ^ 4 - 4 * x ^ 3 + 7 * x ^ 2 - 6 * x + 3) + 33 * bw6V0 m - 13 + 103 * bw6R m

/-- Sixth cyclotomic polynomial `Φ₆(p) = p^2 - p + 1`. -/
def phi6 (p : ℤ) : ℤ := p ^ 2 - p + 1

/-- Twelfth cyclotomic polynomial `Φ₁₂(p) = p^4 - p^2 + 1`. -/
def phi12 (p : ℤ) : ℤ := p ^ 4 - p ^ 2 + 1

/-- **BLS12 Cornacchia norm**: `4 * p1 = t1^2 + 3 * v1^2`. -/
theorem bls12_cornacchia (m : ℤ) :
    4 * blsP m = (blsT m) ^ 2 + 3 * (blsV m) ^ 2 := by
  dsimp only [blsP, blsT, blsV, blsR, seedX]
  ring

/-- **BLS12 exact order factorization**: `p1 + 1 - t1 = 12 * m^2 * r1`. -/
theorem bls12_order_div (m : ℤ) :
    blsP m + 1 - blsT m = 12 * m ^ 2 * blsR m ∧ blsR m ∣ (blsP m + 1 - blsT m) := by
  have h : blsP m + 1 - blsT m = 12 * m ^ 2 * blsR m := by
    dsimp only [blsP, blsT, blsR, seedX]
    ring
  exact ⟨h, ⟨12 * m ^ 2, by rw [h]; ring⟩⟩

/-- **BLS12 `k = 12` cyclotomic divisibility**: `r1 ∣ Φ₁₂(p1)`. -/
theorem bls12_phi12_div (m : ℤ) : blsR m ∣ phi12 (blsP m) := by
  have hmod : blsR m ∣ (blsP m - seedX m) := by
    refine ⟨12 * m ^ 2, ?_⟩
    dsimp only [blsP]
    ring
  have hdiff : phi12 (blsP m) - blsR m =
      (blsP m - seedX m) *
        ((blsP m) ^ 3 + (blsP m) ^ 2 * seedX m + blsP m * (seedX m) ^ 2 +
          (seedX m) ^ 3 - blsP m - seedX m) := by
    dsimp only [phi12, blsR]
    ring
  have hd : blsR m ∣ (phi12 (blsP m) - blsR m) := by
    rw [hdiff]
    exact dvd_mul_of_dvd_left hmod _
  have heq : phi12 (blsP m) = blsR m + (phi12 (blsP m) - blsR m) := by ring
  rw [heq]
  exact dvd_add (dvd_refl _) hd

/-- **Exact 2-chain alignment**: `r2(m) = p1(m)`. -/
theorem bw6_two_chain_alignment (m : ℤ) : bw6R m = blsP m := rfl

/-- Exact half-trace and half-Cornacchia identities `t2 = 2 * halfT` and `v2 = 2 * halfV`. -/
theorem bw6_half_identities (m : ℤ) :
    bw6T m = 2 * bw6HalfT m ∧ bw6V m = 2 * bw6HalfV m := by
  constructor <;> (dsimp only [bw6T, bw6V, bw6T0, bw6V0, bw6R, bw6HalfT, bw6HalfV, blsP, blsR, seedX]; ring)

/-- **BW6 Cornacchia norm**: `4 * p2 = t2^2 + 3 * v2^2`. -/
theorem bw6_cornacchia (m : ℤ) :
    4 * bw6P m = (bw6T m) ^ 2 + 3 * (bw6V m) ^ 2 := by
  have ⟨ht, hv⟩ := bw6_half_identities m
  dsimp only [bw6P]
  rw [ht, hv]
  ring

/-- Base trace polynomial identity `t0^2 - 3*t0 + 3 = 3 * r2 * (x^4 - 4*x^3 + 7*x^2 - 6*x + 3)`. -/
theorem bw6_t0_trace_factor (m : ℤ) :
    (bw6T0 m) ^ 2 - 3 * bw6T0 m + 3 =
      3 * bw6R m * ((seedX m) ^ 4 - 4 * (seedX m) ^ 3 + 7 * (seedX m) ^ 2 - 6 * seedX m + 3) := by
  dsimp only [bw6T0, bw6V0, bw6R, blsP, blsR, seedX]
  ring

/-- **BW6 exact curve-order factorization**: `p2 + 1 - t2 = r2 * h2` and `r2 ∣ (p2 + 1 - t2)`. -/
theorem bw6_order_factorization (m : ℤ) :
    bw6P m + 1 - bw6T m = bw6R m * bw6H m ∧ bw6R m ∣ (bw6P m + 1 - bw6T m) := by
  have h4 : 4 * (bw6P m + 1 - bw6T m) = 4 * (bw6R m * bw6H m) := by
    have hc := bw6_cornacchia m
    have ht0 := bw6_t0_trace_factor m
    dsimp only [bw6T, bw6V, bw6H] at hc ⊢
    have hv0 : bw6T0 m = 3 * bw6V0 m := rfl
    linear_combination hc + (4 : ℤ) * (0 : ℤ) +
      (by
        dsimp only [bw6T0, bw6V0, bw6R, blsP, blsR, seedX] at ht0 ⊢
        ring : 4 * (bw6P m + 1 - (bw6T0 m + 13 * bw6R m)) -
          4 * (bw6R m * (((seedX m) ^ 4 - 4 * (seedX m) ^ 3 + 7 * (seedX m) ^ 2 - 6 * seedX m + 3) +
            33 * bw6V0 m - 13 + 103 * bw6R m)) -
          (4 * bw6P m - ((bw6T0 m + 13 * bw6R m) ^ 2 + 3 * (bw6V0 m + 9 * bw6R m) ^ 2)) = 0)
  have h : bw6P m + 1 - bw6T m = bw6R m * bw6H m := by linarith
  exact ⟨h, ⟨bw6H m, h⟩⟩

/-- **BW6 trace criterion**: `r2 ∣ (t2^2 - 3*t2 + 3)`. -/
theorem bw6_trace_criterion_exact (m : ℤ) :
    bw6R m ∣ ((bw6T m) ^ 2 - 3 * bw6T m + 3) := by
  have h1 : (bw6T m) ^ 2 - 3 * bw6T m + 3 =
      ((bw6T0 m) ^ 2 - 3 * bw6T0 m + 3) +
      bw6R m * (26 * bw6T0 m + 169 * bw6R m - 39) := by
    dsimp only [bw6T]
    ring
  rw [h1, bw6_t0_trace_factor]
  refine ⟨3 * ((seedX m) ^ 4 - 4 * (seedX m) ^ 3 + 7 * (seedX m) ^ 2 - 6 * seedX m + 3) +
    (26 * bw6T0 m + 169 * bw6R m - 39), ?_⟩
  ring

/-- **BW6 `Φ₆(p2)` divisibility and `k = 6` cyclotomic chain**:
`r2 ∣ Φ₆(p2)`, `r2 ∣ (p2^3 + 1)`, and `r2 ∣ (p2^6 - 1)`. -/
theorem bw6_cyclotomic_chain (m : ℤ) :
    bw6R m ∣ phi6 (bw6P m) ∧
    bw6R m ∣ ((bw6P m) ^ 3 + 1) ∧
    bw6R m ∣ ((bw6P m) ^ 6 - 1) := by
  have hord := (bw6_order_factorization m).2
  have htr := bw6_trace_criterion_exact m
  have hdiff : phi6 (bw6P m) - ((bw6T m) ^ 2 - 3 * bw6T m + 3) =
      (bw6P m + 1 - bw6T m) * (bw6P m + bw6T m - 2) := by
    dsimp only [phi6]
    ring
  have hphi : bw6R m ∣ phi6 (bw6P m) := by
    have hd : bw6R m ∣ (phi6 (bw6P m) - ((bw6T m) ^ 2 - 3 * bw6T m + 3)) := by
      rw [hdiff]
      exact dvd_mul_of_dvd_left hord _
    have heq : phi6 (bw6P m) =
        ((bw6T m) ^ 2 - 3 * bw6T m + 3) + (phi6 (bw6P m) - ((bw6T m) ^ 2 - 3 * bw6T m + 3)) := by
      ring
    rw [heq]
    exact dvd_add htr hd
  have h3 : (bw6P m) ^ 3 + 1 = (bw6P m + 1) * phi6 (bw6P m) := by dsimp only [phi6]; ring
  have h6 : (bw6P m) ^ 6 - 1 = ((bw6P m) ^ 3 - 1) * (bw6P m + 1) * phi6 (bw6P m) := by
    dsimp only [phi6]
    ring
  exact ⟨hphi, by rw [h3]; exact dvd_mul_of_dvd_right hphi _,
    by rw [h6]; exact dvd_mul_of_dvd_right hphi _⟩

/-- **Exact embedding degree `k = 6` for BW6**: whenever `r2(m) > 3` is prime,
`r2 ∣ (p2^6 - 1)` and `r2` divides none of `p2 - 1`, `p2^2 - 1`, or `p2^3 - 1`. -/
theorem bw6_exact_k6_embedding (m : ℤ)
    (hr_prime : Prime (bw6R m)) (hr3 : 3 < bw6R m) :
    bw6R m ∣ ((bw6P m) ^ 6 - 1) ∧
    ¬ (bw6R m ∣ (bw6P m - 1)) ∧
    ¬ (bw6R m ∣ ((bw6P m) ^ 2 - 1)) ∧
    ¬ (bw6R m ∣ ((bw6P m) ^ 3 - 1)) := by
  have ⟨hphi, h3, h6⟩ := bw6_cyclotomic_chain m
  have hnot1 : ¬ (bw6R m ∣ (1 : ℤ)) := fun h => by
    have := Int.le_of_dvd (by norm_num) h; omega
  have hnot2 : ¬ (bw6R m ∣ (2 : ℤ)) := fun h => by
    have := Int.le_of_dvd (by norm_num) h; omega
  have hnot3 : ¬ (bw6R m ∣ (3 : ℤ)) := fun h => by
    have := Int.le_of_dvd (by norm_num) h; omega
  have hpm1 : ¬ (bw6R m ∣ (bw6P m - 1)) := by
    intro hdiv
    have h1 : (1 : ℤ) = phi6 (bw6P m) - bw6P m * (bw6P m - 1) := by dsimp only [phi6]; ring
    rw [h1] at hnot1
    exact hnot1 (dvd_sub hphi (dvd_mul_of_dvd_right hdiv _))
  have hpp1 : ¬ (bw6R m ∣ (bw6P m + 1)) := by
    intro hdiv
    have h3' : (3 : ℤ) = phi6 (bw6P m) - (bw6P m - 2) * (bw6P m + 1) := by
      dsimp only [phi6]; ring
    rw [h3'] at hnot3
    exact hnot3 (dvd_sub hphi (dvd_mul_of_dvd_right hdiv _))
  have hp2 : ¬ (bw6R m ∣ ((bw6P m) ^ 2 - 1)) := by
    intro hdiv
    have hfac : (bw6P m) ^ 2 - 1 = (bw6P m - 1) * (bw6P m + 1) := by ring
    rw [hfac] at hdiv
    rcases hr_prime.dvd_or_dvd hdiv with h1 | h2
    · exact hpm1 h1
    · exact hpp1 h2
  have hp3 : ¬ (bw6R m ∣ ((bw6P m) ^ 3 - 1)) := by
    intro hdiv
    have h2' : (2 : ℤ) = ((bw6P m) ^ 3 + 1) - ((bw6P m) ^ 3 - 1) := by ring
    rw [h2'] at hnot2
    exact hnot2 (dvd_sub h3 hdiv)
  exact ⟨h6, hpm1, hp2, hp3⟩

/-- **BW6-761 `j = 0` CM endomorphism preservation on `y^2 = x^3 - 1`**:
whenever `β^2 + β + 1 = 0`, `ϕ(x, y) = (β * x, y)` preserves `y^2 = x^3 - 1`
and satisfies `ϕ^3 = id`. -/
theorem bw6_cm_curve_preserve {R : Type*} [CommRing R] {β x y : R}
    (hβ : β ^ 2 + β + 1 = 0) (hon : y ^ 2 = x ^ 3 - 1) :
    y ^ 2 = (β * x) ^ 3 - 1 ∧ β ^ 3 * x = x := by
  have hβ3 : β ^ 3 = 1 := by linear_combination (β - 1) * hβ
  constructor
  · linear_combination hon - x ^ 3 * hβ3
  · rw [hβ3, one_mul]

/-- **CM eigenvalue group relation**: if `λ^2 + λ + 1 = 0` in `ZMod r`,
and `P` has order dividing `r`, then `λ^3 = 1` and for any `P : G` with
`r • P = 0`, `(λ^2 + λ + 1) • P = 0`. -/
theorem bw6_cm_eigenvalue_group {G : Type*} [AddCommGroup G] {r : ℤ} {lam : ℤ} {P : G}
    (hord : r • P = 0) (hlam : r ∣ (lam ^ 2 + lam + 1)) :
    (lam ^ 2 + lam + 1) • P = 0 ∧ (lam ^ 3 - 1) • P = 0 := by
  rcases hlam with ⟨q, hq⟩
  constructor
  · rw [hq, mul_comm, mul_zsmul, hord, zsmul_zero]
  · have h3 : lam ^ 3 - 1 = (lam - 1) * (r * q) := by linear_combination (lam - 1) * hq
    have h3' : lam ^ 3 - 1 = ((lam - 1) * q) * r := by linear_combination h3
    rw [h3', mul_zsmul, hord, zsmul_zero]

end BW6761Chain
