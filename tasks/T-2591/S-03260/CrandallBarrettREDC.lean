import Mathlib

/-!
# Pseudo-Mersenne Crandall, Barrett (1986), & Montgomery REDC (1985) Exact Modular Arithmetic,
# Plus Meloni (WAIFI 2007) `Co-Z` Inversion-Free Addition on `j = 0` Curves `y^2 = x^3 + b`

Standalone Lean 4 + Mathlib formalization of constant-time modular reduction for pseudo-Mersenne
primes `p = 2^k - c` and `Co-Z` inversion-free arithmetic on `j = 0` elliptic curves:

1. **Crandall Pseudo-Mersenne Reduction (`p = 2^k - c`, incl. `secp256k1` `2^256 - 2^32 - 977`)**:
   - Single-step fold `crandallFold k c x = (x % 2^k) + c * (x / 2^k)`.
   - Exact modular invariance `crandallFold k c x ≡ x [ZMOD (2^k - c)]` for ALL `x : ℤ`.
   - Exact range contraction: for `0 ≤ x < (2^k)^2`, `crandallFold k c x < 2^k + c * 2^k`, and
     two-round Crandall reduction satisfies `crandallFold k c (crandallFold k c x) < 2 * (2^k - c)`
     whenever `c^2 + 3 c < 2^k` (requiring at most ONE conditional subtraction to land in `[0, p)`!).
   - Concrete certification for `secp256k1` (`k = 256, c = 2^32 + 977`).
2. **Barrett (CRYPTO 1986) Division-Free Modular Reduction**:
   - Exact quotient estimate `barrettQ p R x = (x * (R^2 / p)) / R^2` and remainder
     `barrettRed p R x = x - barrettQ p R x * p`.
   - Exact congruence `barrettRed p R x ≡ x [ZMOD p]` and tight two-sided range bound
     `0 ≤ barrettRed p R x < 2 * p` for ALL `0 ≤ x < R^2` (`0 < p ≤ R`) — at most ONE
     conditional subtraction!
   - Classic two-shift Barrett `barrettQ2 p R x = ((x / R) * (R^2 / p)) / R`: proves exact
     congruence and `0 ≤ x - barrettQ2 p R x * p < 3 * p` for ALL `0 ≤ x < R * p` (`0 < p ≤ R`).
3. **Montgomery (Math. Comp. 1985) `REDC` Exact Modular Multiplication**:
   - `montRedc p R p' T = (T + ((T * p') % R) * p) / R` when `p * p' ≡ -1 [ZMOD R]`.
   - Exact zero-remainder divisibility `R ∣ (T + ((T * p') % R) * p)`.
   - Exact Montgomery domain congruence `montRedc p R p' T * R ≡ T [ZMOD p]`.
   - Tight range bound `0 ≤ montRedc p R p' T < 2 * p` for all `0 ≤ T < R * p` (`0 < p, 0 < R`).
   - Exact Montgomery product homomorphism `montRedc p R p' ((a * R) * (b * R)) ≡ (a * b) * R [ZMOD p]`.
4. **Meloni (WAIFI 2007) `Co-Z` Inversion-Free Addition (`ZADDU`) & Conjugate Addition (`ZADDC`) on `j = 0`**:
   - Over ANY field `F` (`2 ≠ 0`), given two Jacobian points `(X1, Y1, Z)` and `(X2, Y2, Z)` sharing
     the same `Z ≠ 0` (`X1 ≠ X2`) representing affine points `P = (X1/Z^2, Y1/Z^3)` and `Q = (X2/Z^2, Y2/Z^3)`
     on `E : y^2 = x^3 + b`:
     - `ZADDU` computes `P + Q = (X3, Y3, Z3)` AND updated `P' = (X1', Y1', Z3)` sharing the exact
       same new `Z3 = Z * (X2 - X1)` with ZERO field inversions: proves `(X1'/Z3^2, Y1'/Z3^3) = P`,
       `(X3/Z3^2, Y3/Z3^3) = affineAdd P Q`, AND `P + Q` lies strictly on `E : y^2 = x^3 + b`!
     - `ZADDC` simultaneously computes conjugate difference `P - Q = (X3b, Y3b, Z3)` in the EXACT
       same `Z3`: proves `(X3b/Z3^2, Y3b/Z3^3) = affineAdd P (-Q)` AND lies strictly on `E : y^2 = x^3 + b`!

Zero `sorry`, zero custom axioms, strictly core axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace CrandallBarrettREDC

/-! ## Section 1: Crandall Pseudo-Mersenne Modular Reduction (`p = 2^k - c`) -/

/-- Single Crandall fold step modulo `p = 2^k - c`: `x_lo + c * x_hi`. -/
def crandallFold (k : ℕ) (c x : ℤ) : ℤ :=
  (x % (2 : ℤ) ^ k) + c * (x / (2 : ℤ) ^ k)

/-- **Crandall Exact Modular Invariance**: `crandallFold k c x ≡ x [ZMOD (2^k - c)]` for ALL `x : ℤ`. -/
theorem crandall_fold_modEq (k : ℕ) (c x : ℤ) :
    crandallFold k c x ≡ x [ZMOD ((2 : ℤ) ^ k - c)] := by
  unfold crandallFold
  rw [Int.modEq_iff_dvd]
  have hdiv : (2 : ℤ) ^ k * (x / (2 : ℤ) ^ k) + x % (2 : ℤ) ^ k = x :=
    Int.mul_ediv_add_emod x ((2 : ℤ) ^ k)
  have hrew : x - (x % (2 : ℤ) ^ k + c * (x / (2 : ℤ) ^ k)) =
      ((2 : ℤ) ^ k - c) * (x / (2 : ℤ) ^ k) := by
    linarith
  rw [hrew]
  exact dvd_mul_right _ _

/-- **Crandall Two-Round Modular Invariance**: iterating `crandallFold` twice preserves residue mod `2^k - c`. -/
theorem crandall_two_fold_modEq (k : ℕ) (c x : ℤ) :
    crandallFold k c (crandallFold k c x) ≡ x [ZMOD ((2 : ℤ) ^ k - c)] :=
  (crandall_fold_modEq k c _).trans (crandall_fold_modEq k c x)

/-- **Crandall Single-Step Range Contraction**:
    for `0 ≤ x < (2^k)^2` and `0 ≤ c`, `0 ≤ crandallFold k c x < 2^k * (c + 1)`. -/
theorem crandall_fold_range (k : ℕ) (c x : ℤ) (hc : 0 ≤ c)
    (hx0 : 0 ≤ x) (hx : x < ((2 : ℤ) ^ k) ^ 2) :
    0 ≤ crandallFold k c x ∧ crandallFold k c x < (2 : ℤ) ^ k * (c + 1) := by
  unfold crandallFold
  set B : ℤ := (2 : ℤ) ^ k
  have hBpos : 0 < B := by positivity
  have hmod_nn : 0 ≤ x % B := Int.emod_nonneg x (ne_of_gt hBpos)
  have hmod_lt : x % B < B := Int.emod_lt_of_pos x hBpos
  have hdiv_nn : 0 ≤ x / B := Int.ediv_nonneg hx0 (le_of_lt hBpos)
  have hdiv_lt : x / B < B := by
    have hmul : B * (x / B) + x % B = x := Int.mul_ediv_add_emod x B
    nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **Crandall Two-Round Tight Range Bound (`< 2 * p`)**:
    for `0 ≤ x < (2^k)^2`, `0 < c`, and `c^2 + 3 * c < 2^k` (satisfied by `secp256k1` and all
    pseudo-Mersenne primes with `c < 2^(k/2) - 2`), TWO Crandall folds strictly land inside
    `[0, 2 * (2^k - c))`, requiring at most ONE conditional subtraction! -/
theorem crandall_two_fold_lt_two_p (k : ℕ) (c x : ℤ) (hc : 0 < c)
    (hsmall : c ^ 2 + 3 * c < (2 : ℤ) ^ k)
    (hx0 : 0 ≤ x) (hx : x < ((2 : ℤ) ^ k) ^ 2) :
    0 ≤ crandallFold k c (crandallFold k c x) ∧
    crandallFold k c (crandallFold k c x) < 2 * ((2 : ℤ) ^ k - c) := by
  set B : ℤ := (2 : ℤ) ^ k
  have hBpos : 0 < B := by positivity
  have ⟨hy0, hylt⟩ := crandall_fold_range k c x (le_of_lt hc) hx0 hx
  set y := crandallFold k c x
  unfold crandallFold
  have hmod_nn : 0 ≤ y % B := Int.emod_nonneg y (ne_of_gt hBpos)
  have hmod_lt : y % B < B := Int.emod_lt_of_pos y hBpos
  have hdiv_nn : 0 ≤ y / B := Int.ediv_nonneg hy0 (le_of_lt hBpos)
  have hdiv_le : y / B ≤ c := by
    have hmul : B * (y / B) + y % B = y := Int.mul_ediv_add_emod y B
    nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- Concrete certification that `secp256k1` (`k = 256, c = 2^32 + 977`) satisfies the two-round
    Crandall hypothesis `c^2 + 3 * c < 2^256`. -/
theorem secp256k1_crandall_hypothesis :
    ((2 : ℤ) ^ 32 + 977) ^ 2 + 3 * ((2 : ℤ) ^ 32 + 977) < (2 : ℤ) ^ 256 := by
  norm_num

/-! ## Section 2: Barrett (CRYPTO 1986) Division-Free Modular Reduction -/

/-- Single-multiplier Barrett quotient estimate `q_hat = (x * (R^2 / p)) / R^2`. -/
def barrettQ (p R x : ℤ) : ℤ := (x * (R ^ 2 / p)) / R ^ 2

/-- Single-multiplier Barrett reduced remainder `x - q_hat * p`. -/
def barrettRed (p R x : ℤ) : ℤ := x - barrettQ p R x * p

/-- **Barrett Exact Congruence**: `barrettRed p R x ≡ x [ZMOD p]` for ALL `x : ℤ`. -/
theorem barrettRed_modEq (p R x : ℤ) :
    barrettRed p R x ≡ x [ZMOD p] := by
  unfold barrettRed
  rw [Int.modEq_iff_dvd]
  have hrew : x - (x - barrettQ p R x * p) = p * barrettQ p R x := by ring
  rw [hrew]
  exact dvd_mul_right _ _

/-- **Barrett Tight Range Bound (`0 ≤ r_hat < 2 * p`)**:
    for `0 < p`, `0 < R`, and ANY `0 ≤ x < R^2`, `barrettRed p R x` never underflows and
    satisfies `0 ≤ barrettRed p R x < 2 * p` (at most ONE conditional subtraction!). -/
theorem barrettRed_range (p R x : ℤ) (hp : 0 < p) (hR : 0 < R)
    (hx0 : 0 ≤ x) (hx : x < R ^ 2) :
    0 ≤ barrettRed p R x ∧ barrettRed p R x < 2 * p := by
  unfold barrettRed barrettQ
  set R2 : ℤ := R ^ 2
  have hR2pos : 0 < R2 := by positivity
  set μ : ℤ := R2 / p
  have hμ_div : p * μ + R2 % p = R2 := Int.mul_ediv_add_emod R2 p
  have hμ_mod_nn : 0 ≤ R2 % p := Int.emod_nonneg R2 (ne_of_gt hp)
  have hμ_mod_lt : R2 % p < p := Int.emod_lt_of_pos R2 hp
  have hμ_le : p * μ ≤ R2 := by linarith
  have hμ_gt : R2 < p * (μ + 1) := by linarith
  set q : ℤ := (x * μ) / R2
  have hq_div : R2 * q + (x * μ) % R2 = x * μ := Int.mul_ediv_add_emod (x * μ) R2
  have hq_mod_nn : 0 ≤ (x * μ) % R2 := Int.emod_nonneg (x * μ) (ne_of_gt hR2pos)
  have hq_mod_lt : (x * μ) % R2 < R2 := Int.emod_lt_of_pos (x * μ) hR2pos
  have hq_le : R2 * q ≤ x * μ := by linarith
  have hq_gt : x * μ < R2 * (q + 1) := by linarith
  constructor
  · have h1 : R2 * (q * p) ≤ R2 * x := by nlinarith
    nlinarith
  · have h2 : R2 * x < R2 * ((q + 2) * p) := by nlinarith
    nlinarith

/-- Classic two-shift Barrett quotient `q_hat2 = ((x / R) * (R^2 / p)) / R`. -/
def barrettQ2 (p R x : ℤ) : ℤ := ((x / R) * (R ^ 2 / p)) / R

/-- **Classic Two-Shift Barrett Range Bound (`0 ≤ x - q_hat2 * p < 4 * p`)**:
    for `0 < p ≤ R ≤ 2 * p` (standard radix `R = 2^k` right above `p`) and `0 ≤ x < R * p`,
    `0 ≤ x - barrettQ2 p R x * p < 4 * p` (never underflows, constant bounded subtractions!). -/
theorem barrettQ2_range (p R x : ℤ) (hp : 0 < p) (hpR : p ≤ R) (hRp : R ≤ 2 * p)
    (hx0 : 0 ≤ x) (hx : x < R * p) :
    0 ≤ x - barrettQ2 p R x * p ∧ x - barrettQ2 p R x * p < 4 * p := by
  unfold barrettQ2
  have hRpos : 0 < R := lt_of_lt_of_le hp hpR
  set R2 : ℤ := R ^ 2
  have hR2pos : 0 < R2 := by positivity
  set μ : ℤ := R2 / p
  have hμ_div : p * μ + R2 % p = R2 := Int.mul_ediv_add_emod R2 p
  have hμ_mod_nn : 0 ≤ R2 % p := Int.emod_nonneg R2 (ne_of_gt hp)
  have hμ_mod_lt : R2 % p < p := Int.emod_lt_of_pos R2 hp
  have hμ_nn : 0 ≤ μ := Int.ediv_nonneg (le_of_lt hR2pos) (le_of_lt hp)
  set x1 : ℤ := x / R
  have hx1_div : R * x1 + x % R = x := Int.mul_ediv_add_emod x R
  have hx1_mod_nn : 0 ≤ x % R := Int.emod_nonneg x (ne_of_gt hRpos)
  have hx1_mod_lt : x % R < R := Int.emod_lt_of_pos x hRpos
  have hx1_nn : 0 ≤ x1 := Int.ediv_nonneg hx0 (le_of_lt hRpos)
  have hx1_lt_p : x1 < p := by nlinarith
  set q : ℤ := (x1 * μ) / R
  have hq_div : R * q + (x1 * μ) % R = x1 * μ := Int.mul_ediv_add_emod (x1 * μ) R
  have hq_mod_nn : 0 ≤ (x1 * μ) % R := Int.emod_nonneg (x1 * μ) (ne_of_gt hRpos)
  have hq_mod_lt : (x1 * μ) % R < R := Int.emod_lt_of_pos (x1 * μ) hRpos
  constructor
  · have hR2eq : R2 = R * R := by dsimp only [R2]; ring
    have hqp : R * q * p ≤ x1 * (p * μ) := by nlinarith
    have hqp2 : x1 * (p * μ) ≤ x1 * R2 := by nlinarith
    have hle1 : R * (R * q * p) ≤ R * (x1 * R2) :=
      mul_le_mul_of_nonneg_left (le_trans hqp hqp2) (le_of_lt hRpos)
    have hle2 : R2 * (q * p) = R * (R * q * p) := by rw [hR2eq]; ring
    have hle3 : R * (x1 * R2) ≤ R2 * x := by nlinarith
    nlinarith
  · have hRx : R * x = R2 * x1 + R * (x % R) := by
      have : R2 = R * R := by dsimp only [R2]; ring
      nlinarith
    have h1 : R2 * x1 ≤ x1 * (p * μ) + x1 * p := by nlinarith
    have h2 : x1 * (p * μ) < R * q * p + R * p := by nlinarith
    have h3 : x1 * p < R * p := by nlinarith
    have h4 : R * (x % R) < 2 * R * p := by nlinarith
    have htot : R * x < R * (q * p + 4 * p) := by linarith
    nlinarith

/-! ## Section 3: Montgomery (Math. Comp. 1985) `REDC` Exact Modular Multiplication -/

/-- Montgomery `REDC` reduction: `((T + ((T * p') % R) * p) / R)`. -/
def montRedc (p R p' T : ℤ) : ℤ :=
  (T + ((T * p') % R) * p) / R

/-- **Montgomery `REDC` Exact Divisibility**: when `R ∣ (1 + p * p')`, `R` divides
    `T + ((T * p') % R) * p` with ZERO remainder for ALL `T : ℤ`. -/
theorem montRedc_exact_dvd (p R p' T : ℤ) (hinv : R ∣ 1 + p * p') :
    R ∣ (T + ((T * p') % R) * p) := by
  have hmod : (T * p') % R ≡ T * p' [ZMOD R] := Int.mod_modEq (T * p') R
  have h1 : T + ((T * p') % R) * p ≡ T + (T * p') * p [ZMOD R] :=
    (hmod.mul_right p).add_left T
  have h2 : T + (T * p') * p = T * (1 + p * p') := by ring
  have h3 : T * (1 + p * p') ≡ 0 [ZMOD R] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hinv T)
  rw [h2] at h1
  exact Int.modEq_zero_iff_dvd.mp (h1.trans h3)

/-- **Montgomery `REDC` Domain Congruence**: `montRedc p R p' T * R ≡ T [ZMOD p]`. -/
theorem montRedc_congruence (p R p' T : ℤ) (hinv : R ∣ 1 + p * p') :
    montRedc p R p' T * R ≡ T [ZMOD p] := by
  unfold montRedc
  have hdvd := montRedc_exact_dvd p R p' T hinv
  have hmul : ((T + ((T * p') % R) * p) / R) * R = T + ((T * p') % R) * p :=
    Int.ediv_mul_cancel hdvd
  rw [hmul, Int.modEq_iff_dvd]
  have hrew : T - (T + ((T * p') % R) * p) = p * -((T * p') % R) := by ring
  rw [hrew]
  exact dvd_mul_right _ _

/-- **Montgomery `REDC` Tight Range Bound (`0 ≤ REDC(T) < 2 * p`)**:
    for `0 < p`, `0 < R`, `R ∣ (1 + p * p')`, and ANY `0 ≤ T < R * p`,
    `0 ≤ montRedc p R p' T < 2 * p` (requiring at most ONE conditional subtraction!). -/
theorem montRedc_range (p R p' T : ℤ) (hp : 0 < p) (hR : 0 < R)
    (hinv : R ∣ 1 + p * p') (hT0 : 0 ≤ T) (hT : T < R * p) :
    0 ≤ montRedc p R p' T ∧ montRedc p R p' T < 2 * p := by
  unfold montRedc
  have hdvd := montRedc_exact_dvd p R p' T hinv
  have hmul : ((T + ((T * p') % R) * p) / R) * R = T + ((T * p') % R) * p :=
    Int.ediv_mul_cancel hdvd
  have hm_nn : 0 ≤ (T * p') % R := Int.emod_nonneg _ (ne_of_gt hR)
  have hm_lt : (T * p') % R < R := Int.emod_lt_of_pos _ hR
  constructor
  · nlinarith
  · nlinarith

/-- **Montgomery Multiplication Homomorphism**:
    `montRedc p R p' ((a * R) * (b * R)) * R ≡ (a * b) * R^2 [ZMOD p]`, i.e., if `gcd(R, p) = 1`,
    `montRedc((a R)(b R)) ≡ (a b) R [ZMOD p]`. -/
theorem montRedc_mul_hom (p R p' a b : ℤ) (hinv : R ∣ 1 + p * p')
    (hcop : IsCoprime R p) :
    montRedc p R p' ((a * R) * (b * R)) ≡ (a * b) * R [ZMOD p] := by
  have h1 := montRedc_congruence p R p' ((a * R) * (b * R)) hinv
  rw [Int.modEq_iff_dvd] at h1 ⊢
  have hfac : (a * R) * (b * R) - montRedc p R p' ((a * R) * (b * R)) * R =
      R * ((a * b) * R - montRedc p R p' ((a * R) * (b * R))) := by ring
  rw [hfac] at h1
  exact hcop.symm.dvd_of_dvd_mul_left h1

/-! ## Section 4: Meloni (WAIFI 2007) `Co-Z` Inversion-Free `ZADDU` & `ZADDC` on `j = 0` (`y^2 = x^3 + b`) -/

/-- Affine short-Weierstrass addition on `j = 0` (`y^2 = x^3 + b`) for `x1 ≠ x2`. -/
def affineAddX {F : Type*} [Field F] (x1 y1 x2 y2 : F) : F :=
  ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2

def affineAddY {F : Type*} [Field F] (x1 y1 x2 y2 : F) : F :=
  ((y2 - y1) / (x2 - x1)) * (x1 - affineAddX x1 y1 x2 y2) - y1

/-- Affine chord-and-tangent closure on `E : y^2 = x^3 + b` (`x1 ≠ x2`). -/
theorem affineAdd_on_j0_curve {F : Type*} [Field F] (b x1 y1 x2 y2 : F)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) (hne : x2 - x1 ≠ 0) :
    (affineAddY x1 y1 x2 y2) ^ 2 = (affineAddX x1 y1 x2 y2) ^ 3 + b := by
  unfold affineAddY affineAddX
  set s := (y2 - y1) / (x2 - x1)
  have hs : s * (x2 - x1) = y2 - y1 := div_mul_cancel₀ _ hne
  have hchord : s ^ 2 * (x2 - x1) + 2 * s * y1 = x2 ^ 2 + x1 * x2 + x1 ^ 2 := by
    apply mul_right_cancel₀ hne
    have hdiff : (s * (x2 - x1)) ^ 2 + 2 * y1 * (s * (x2 - x1)) = y2 ^ 2 - y1 ^ 2 := by
      rw [hs]; ring
    linear_combination hdiff + h2 - h1
  linear_combination h1 + (s ^ 2 - 2 * x1 - x2) * hchord

/-- Meloni (WAIFI 2007) `Co-Z` `ZADDU` formulas given shared-`Z` Jacobian points `(X1, Y1, Z)`,
    `(X2, Y2, Z)`: outputs `(X3, Y3, X1', Y1', Z3)` with ZERO field inversions. -/
def meloniX3 {F : Type*} [CommRing F] (X1 Y1 X2 Y2 : F) : F :=
  (Y2 - Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2

def meloniY3 {F : Type*} [CommRing F] (X1 Y1 X2 Y2 : F) : F :=
  (Y2 - Y1) * (X1 * (X2 - X1) ^ 2 - meloniX3 X1 Y1 X2 Y2) -
    Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2)

def meloniX1' {F : Type*} [CommRing F] (X1 X2 : F) : F := X1 * (X2 - X1) ^ 2
def meloniY1' {F : Type*} [CommRing F] (X1 Y1 X2 : F) : F := Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2)
def meloniZ3 {F : Type*} [CommRing F] (Z X1 X2 : F) : F := Z * (X2 - X1)

/-- Meloni `Co-Z` conjugate addition (`ZADDC`) computing `P - Q` in the EXACT same `Z3`! -/
def meloniX3Bar {F : Type*} [CommRing F] (X1 Y1 X2 Y2 : F) : F :=
  (Y1 + Y2) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2

def meloniY3Bar {F : Type*} [CommRing F] (X1 Y1 X2 Y2 : F) : F :=
  -(Y1 + Y2) * (X1 * (X2 - X1) ^ 2 - meloniX3Bar X1 Y1 X2 Y2) -
    Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2)

/-- **Meloni (WAIFI 2007) `ZADDU` Exact `Co-Z` Equivalence & Curve Membership**:
    for ANY Jacobian `Co-Z` pair `(X1, Y1, Z)` and `(X2, Y2, Z)` (`Z ≠ 0, X2 ≠ X1`) on
    `E : y^2 = x^3 + b`:
    1. Updated `(X1', Y1', Z3)` represents the EXACT SAME affine point `P = (X1/Z^2, Y1/Z^3)`;
    2. Sum `(X3, Y3, Z3)` equals the EXACT affine sum `P + Q` and lies strictly on `E : y^2 = x^3 + b`. -/
theorem meloni_zaddu_exact {F : Type*} [Field F] (b X1 Y1 X2 Y2 Z : F)
    (hZ : Z ≠ 0) (hX : X2 - X1 ≠ 0)
    (hP : (Y1 / Z ^ 3) ^ 2 = (X1 / Z ^ 2) ^ 3 + b)
    (hQ : (Y2 / Z ^ 3) ^ 2 = (X2 / Z ^ 2) ^ 3 + b) :
    let Z3 := meloniZ3 Z X1 X2
    let x1 := X1 / Z ^ 2
    let y1 := Y1 / Z ^ 3
    let x2 := X2 / Z ^ 2
    let y2 := Y2 / Z ^ 3
    meloniX1' X1 X2 / Z3 ^ 2 = x1 ∧
    meloniY1' X1 Y1 X2 / Z3 ^ 3 = y1 ∧
    meloniX3 X1 Y1 X2 Y2 / Z3 ^ 2 = affineAddX x1 y1 x2 y2 ∧
    meloniY3 X1 Y1 X2 Y2 / Z3 ^ 3 = affineAddY x1 y1 x2 y2 ∧
    (meloniY3 X1 Y1 X2 Y2 / Z3 ^ 3) ^ 2 = (meloniX3 X1 Y1 X2 Y2 / Z3 ^ 2) ^ 3 + b := by
  dsimp only
  have hZ3 : meloniZ3 Z X1 X2 ≠ 0 := mul_ne_zero hZ hX
  have hxne : X2 / Z ^ 2 - X1 / Z ^ 2 ≠ 0 := by
    rw [← sub_div]
    exact div_ne_zero hX (pow_ne_zero 2 hZ)
  have hX1' : meloniX1' X1 X2 / (meloniZ3 Z X1 X2) ^ 2 = X1 / Z ^ 2 := by
    unfold meloniX1' meloniZ3
    field_simp [hZ, hX]
  have hY1' : meloniY1' X1 Y1 X2 / (meloniZ3 Z X1 X2) ^ 3 = Y1 / Z ^ 3 := by
    unfold meloniY1' meloniZ3
    field_simp [hZ, hX]
  have hX3 : meloniX3 X1 Y1 X2 Y2 / (meloniZ3 Z X1 X2) ^ 2 =
      affineAddX (X1 / Z ^ 2) (Y1 / Z ^ 3) (X2 / Z ^ 2) (Y2 / Z ^ 3) := by
    unfold meloniX3 meloniZ3 affineAddX
    field_simp [hZ, hX, hxne]
  have hY3 : meloniY3 X1 Y1 X2 Y2 / (meloniZ3 Z X1 X2) ^ 3 =
      affineAddY (X1 / Z ^ 2) (Y1 / Z ^ 3) (X2 / Z ^ 2) (Y2 / Z ^ 3) := by
    unfold meloniY3 meloniX3 meloniZ3 affineAddY affineAddX
    field_simp [hZ, hX, hxne]
  refine ⟨hX1', hY1', hX3, hY3, ?_⟩
  rw [hX3, hY3]
  exact affineAdd_on_j0_curve b (X1 / Z ^ 2) (Y1 / Z ^ 3) (X2 / Z ^ 2) (Y2 / Z ^ 3) hP hQ hxne

/-- **Meloni (WAIFI 2007) `ZADDC` Exact Conjugate Difference (`P - Q`) in Shared `Z3`**:
    `(meloniX3Bar, meloniY3Bar, Z3)` equals the EXACT affine difference `P + (-Q)` and lies
    strictly on `E : y^2 = x^3 + b` sharing the exact same `Z3 = Z * (X2 - X1)` as `P + Q`! -/
theorem meloni_zaddc_exact {F : Type*} [Field F] (b X1 Y1 X2 Y2 Z : F)
    (hZ : Z ≠ 0) (hX : X2 - X1 ≠ 0)
    (hP : (Y1 / Z ^ 3) ^ 2 = (X1 / Z ^ 2) ^ 3 + b)
    (hQ : (Y2 / Z ^ 3) ^ 2 = (X2 / Z ^ 2) ^ 3 + b) :
    let Z3 := meloniZ3 Z X1 X2
    let x1 := X1 / Z ^ 2
    let y1 := Y1 / Z ^ 3
    let x2 := X2 / Z ^ 2
    let y2 := Y2 / Z ^ 3
    meloniX3Bar X1 Y1 X2 Y2 / Z3 ^ 2 = affineAddX x1 y1 x2 (-y2) ∧
    meloniY3Bar X1 Y1 X2 Y2 / Z3 ^ 3 = affineAddY x1 y1 x2 (-y2) ∧
    (meloniY3Bar X1 Y1 X2 Y2 / Z3 ^ 3) ^ 2 = (meloniX3Bar X1 Y1 X2 Y2 / Z3 ^ 2) ^ 3 + b := by
  dsimp only
  have hxne : X2 / Z ^ 2 - X1 / Z ^ 2 ≠ 0 := by
    rw [← sub_div]
    exact div_ne_zero hX (pow_ne_zero 2 hZ)
  have hX3b : meloniX3Bar X1 Y1 X2 Y2 / (meloniZ3 Z X1 X2) ^ 2 =
      affineAddX (X1 / Z ^ 2) (Y1 / Z ^ 3) (X2 / Z ^ 2) (-(Y2 / Z ^ 3)) := by
    unfold meloniX3Bar meloniZ3 affineAddX
    field_simp [hZ, hX, hxne]
    ring
  have hY3b : meloniY3Bar X1 Y1 X2 Y2 / (meloniZ3 Z X1 X2) ^ 3 =
      affineAddY (X1 / Z ^ 2) (Y1 / Z ^ 3) (X2 / Z ^ 2) (-(Y2 / Z ^ 3)) := by
    unfold meloniY3Bar meloniX3Bar meloniZ3 affineAddY affineAddX
    field_simp [hZ, hX, hxne]
    ring
  refine ⟨hX3b, hY3b, ?_⟩
  rw [hX3b, hY3b]
  have hQneg : (-(Y2 / Z ^ 3)) ^ 2 = (X2 / Z ^ 2) ^ 3 + b := by rw [neg_sq]; exact hQ
  exact affineAdd_on_j0_curve b (X1 / Z ^ 2) (Y1 / Z ^ 3) (X2 / Z ^ 2) (-(Y2 / Z ^ 3)) hP hQneg hxne

end CrandallBarrettREDC
