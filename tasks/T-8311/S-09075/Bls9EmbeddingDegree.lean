import Mathlib.Tactic

/-!
# T-8311 companion: BLS9 cyclotomic Phi_9(p_9) divisibility and odd embedding degree k = 9

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R399J0`.

Proves `ECDLP.R399J0.H3`: for the BLS9 family (`x = 3*u + 1`),
  1. `bls9R u ∣ (bls9P u ^ 6 + bls9P u ^ 3 + 1)`,
  2. `bls9P u ^ 9 - 1 = (bls9P u ^ 3 - 1) * (bls9P u ^ 6 + bls9P u ^ 3 + 1)`,
  3. `bls9R u ∣ (bls9P u ^ 9 - 1)`.

Companion theorems prove universal exact minimality of the embedding degree `k = 9`:
  - `bls9_bezout_x3_sub_1`: `bls9R u - (x^3 + 2) * (9*u^3 + 9*u^2 + 3*u) = 1`,
    giving `IsCoprime (bls9R u) (bls9P u ^ 3 - 1)` and `IsCoprime (bls9R u) (bls9P u - 1)`.
  - `bls9_not_dvd_proper_divisors`: whenever `1 < bls9R u`, both
    `¬ (bls9R u ∣ (bls9P u - 1))` and `¬ (bls9R u ∣ (bls9P u ^ 3 - 1))`.
  - `bls9_cubic_twist_ready`: `3 ∣ (bls9P u - 1)` and `9 ∣ (bls9P u ^ 3 - 1)`.
-/

namespace ECDLP.R399J0

/-- BLS9 seed parameter `x(u) = 3*u + 1`. -/
def bls9X (u : ℤ) : ℤ := 3 * u + 1

/-- BLS9 integral prime-order subgroup polynomial `r_9(u) = (x^6 + x^3 + 1) / 3`. -/
def bls9R (u : ℤ) : ℤ :=
  243 * u ^ 6 + 486 * u ^ 5 + 405 * u ^ 4 + 189 * u ^ 3 + 54 * u ^ 2 + 9 * u + 1

/-- BLS9 base-field prime polynomial `p_9(u) = 9 * u^2 * r_9(u) + x`. -/
def bls9P (u : ℤ) : ℤ := 9 * u ^ 2 * bls9R u + bls9X u

/-- **T-8311 target theorem `ECDLP.R399J0.H3`**: cyclotomic `Phi_9(p_9)`
divisibility and `p_9^9 - 1 = (p_9^3 - 1) * Phi_9(p_9)` factorization for all `u : ℤ`. -/
theorem H3 (u : ℤ) :
    bls9R u ∣ (bls9P u ^ 6 + bls9P u ^ 3 + 1) ∧
    bls9P u ^ 9 - 1 = (bls9P u ^ 3 - 1) * (bls9P u ^ 6 + bls9P u ^ 3 + 1) ∧
    bls9R u ∣ (bls9P u ^ 9 - 1) := by
  have h3r : 3 * bls9R u = bls9X u ^ 6 + bls9X u ^ 3 + 1 := by
    dsimp only [bls9R, bls9X]
    ring
  have hmod : bls9P u ≡ bls9X u [ZMOD bls9R u] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-9 * u ^ 2, ?_⟩
    dsimp only [bls9P]
    ring
  have hphi : bls9P u ^ 6 + bls9P u ^ 3 + 1 ≡
      bls9X u ^ 6 + bls9X u ^ 3 + 1 [ZMOD bls9R u] :=
    ((hmod.pow 6).add (hmod.pow 3)).add (Int.ModEq.refl 1)
  have hzero : bls9X u ^ 6 + bls9X u ^ 3 + 1 ≡ 0 [ZMOD bls9R u] := by
    rw [Int.modEq_zero_iff_dvd]
    exact ⟨3, by linarith⟩
  have hdvd_phi : bls9R u ∣ (bls9P u ^ 6 + bls9P u ^ 3 + 1) :=
    Int.modEq_zero_iff_dvd.mp (hphi.trans hzero)
  have hfac : bls9P u ^ 9 - 1 =
      (bls9P u ^ 3 - 1) * (bls9P u ^ 6 + bls9P u ^ 3 + 1) := by
    ring
  have hdvd_9 : bls9R u ∣ (bls9P u ^ 9 - 1) := by
    rw [hfac]
    exact dvd_mul_of_dvd_right hdvd_phi _
  exact ⟨hdvd_phi, hfac, hdvd_9⟩

/-- Explicit Bézout coprimality of `r_9(u)` with `p_9(u)^3 - 1` and `p_9(u) - 1`:
since `r_9(u) - (x^3 + 2)*(9*u^3 + 9*u^2 + 3*u) = 1`, `IsCoprime r_9 (x^3 - 1)`
and hence `IsCoprime r_9 (p_9^3 - 1)` and `IsCoprime r_9 (p_9 - 1)` for all `u : ℤ`. -/
theorem bls9_coprime_proper_divisors (u : ℤ) :
    bls9R u - (bls9X u ^ 3 + 2) * (9 * u ^ 3 + 9 * u ^ 2 + 3 * u) = 1 ∧
    IsCoprime (bls9R u) (bls9P u ^ 3 - 1) ∧
    IsCoprime (bls9R u) (bls9P u - 1) := by
  have hbez : bls9R u - (bls9X u ^ 3 + 2) * (9 * u ^ 3 + 9 * u ^ 2 + 3 * u) = 1 := by
    dsimp only [bls9R, bls9X]
    ring
  have h3 : IsCoprime (bls9R u) 3 := by
    refine ⟨1, -(81 * u ^ 6 + 162 * u ^ 5 + 135 * u ^ 4 + 63 * u ^ 3 + 18 * u ^ 2 + 3 * u), ?_⟩
    dsimp only [bls9R]
    ring
  have hquot : IsCoprime (bls9R u) (9 * u ^ 3 + 9 * u ^ 2 + 3 * u) := by
    refine ⟨1, -(bls9X u ^ 3 + 2), ?_⟩
    linear_combination hbez
  have hx3_eq : bls9X u ^ 3 - 1 = 3 * (9 * u ^ 3 + 9 * u ^ 2 + 3 * u) := by
    dsimp only [bls9X]
    ring
  have hcop_x3 : IsCoprime (bls9R u) (bls9X u ^ 3 - 1) := by
    rw [hx3_eq]
    exact h3.mul_right hquot
  have hdiff : bls9R u ∣ ((bls9P u ^ 3 - 1) - (bls9X u ^ 3 - 1)) := by
    refine ⟨9 * u ^ 2 * (bls9P u ^ 2 + bls9P u * bls9X u + bls9X u ^ 2), ?_⟩
    have hpx : bls9P u - bls9X u = 9 * u ^ 2 * bls9R u := by
      dsimp only [bls9P]
      ring
    linear_combination (bls9P u ^ 2 + bls9P u * bls9X u + bls9X u ^ 2) * hpx
  rcases hcop_x3 with ⟨a, b, hab⟩
  rcases hdiff with ⟨q, hq⟩
  have hcop_p3 : IsCoprime (bls9R u) (bls9P u ^ 3 - 1) := by
    refine ⟨a - b * q, b, ?_⟩
    linear_combination hab + b * hq
  have hfac_p3 : bls9P u ^ 3 - 1 = (bls9P u - 1) * (bls9P u ^ 2 + bls9P u + 1) := by
    ring
  have hcop_p1 : IsCoprime (bls9R u) (bls9P u - 1) := by
    rcases hcop_p3 with ⟨a', b', hab'⟩
    refine ⟨a', b' * (bls9P u ^ 2 + bls9P u + 1), ?_⟩
    linear_combination hab' + b' * hfac_p3
  exact ⟨hbez, hcop_p3, hcop_p1⟩

/-- Exact minimality of embedding degree `k = 9`: whenever `1 < bls9R u`,
`bls9R u` divides neither `p_9(u) - 1` nor `p_9(u)^3 - 1`. -/
theorem bls9_not_dvd_proper_divisors (u : ℤ) (hr : 1 < bls9R u) :
    ¬ (bls9R u ∣ (bls9P u - 1)) ∧ ¬ (bls9R u ∣ (bls9P u ^ 3 - 1)) := by
  have hcop := bls9_coprime_proper_divisors u
  constructor
  · intro hdvd
    rcases hcop.2.2 with ⟨a, b, hab⟩
    rcases hdvd with ⟨q, hq⟩
    have h1 : bls9R u ∣ 1 := ⟨a + b * q, by linear_combination -hab + b * hq⟩
    have hle : bls9R u ≤ 1 := Int.le_of_dvd (by norm_num) h1
    omega
  · intro hdvd
    rcases hcop.2.1 with ⟨a, b, hab⟩
    rcases hdvd with ⟨q, hq⟩
    have h1 : bls9R u ∣ 1 := ⟨a + b * q, by linear_combination -hab + b * hq⟩
    have hle : bls9R u ≤ 1 := Int.le_of_dvd (by norm_num) h1
    omega

/-- Cubic-twist divisibility over `F_{p^3}`: `3 ∣ (p_9(u) - 1)` and
`9 ∣ (p_9(u)^3 - 1)` for every `u : ℤ`. -/
theorem bls9_cubic_twist_ready (u : ℤ) :
    3 ∣ (bls9P u - 1) ∧ 9 ∣ (bls9P u ^ 3 - 1) := by
  have hp1 : bls9P u - 1 = 3 * (3 * u ^ 2 * bls9R u + u) := by
    dsimp only [bls9P, bls9X]
    ring
  refine ⟨⟨3 * u ^ 2 * bls9R u + u, hp1⟩, ?_⟩
  set m : ℤ := 3 * u ^ 2 * bls9R u + u
  have hp : bls9P u = 3 * m + 1 := by linarith
  refine ⟨3 * m ^ 3 + 3 * m ^ 2 + m, ?_⟩
  rw [hp]
  ring

end ECDLP.R399J0
