import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# T-2435: BLS Signature Unforgeability from BDH in the Algebraic Group Model (Lean 4)

This standalone Lean 4 + Mathlib file machine-checks the exact finite Algebraic Group Model (AGM)
reduction for Boneh-Lynn-Shacham (BLS) signature unforgeability from BDH/co-CDH/ECDLP, the
fresh-message requirement (both sufficiency and necessity), the `q_S * 2 / r` multi-query union
bound, and the exact tightness comparison against the `T-2414` generic bilinear-group bound
`(C(M, 2) + M) * d / r`:

1. **Type-III Prime-Order Bilinear Group Core & BLS Primitives**:
   - `scalarMul` over prime `ZMod r`, additive/scalar linearity, prime-order closure.
   - `BilinearGroup G1 G2 GT r` with bilinearity (`e_scalarMul_left/right`, `e_sum_left/right`)
     and non-degeneracy (`scalarMul_PT_inj`).
   - `bls_completeness`, `bls_uniqueness`, `bls_signing_query_sim`, `bls_forgery_to_bdh`
     (constructive extraction of BOTH co-CDH `e(W, P2) = [a * b]PT` and BDH `e(W, C) = [a * b * c]PT`),
     and `bls_forgery_to_cdh_exact`.

2. **Exact Finite AGM Reduction & Degree-`<= 2` BDH Polynomial (`agmBlsPoly`)**:
   - Given public key `pk = [x]P2` (co-image `X1 = [x]P1`), `q_S` signing queries `H(m_i) = [u_i]P1`
     with signatures `σ_i = [u_i]X1 = [u_i * x]P1`, and a fresh challenge `H(m*) = [c]X1 + [d]P1`
     (`c ≠ 0`), any AGM adversary's algebraic representation `(α0, αpk, β, γ, δ)` produces
     `σ* = [α0]P1 + [αpk]X1 + ∑ [β_i]H(m_i) + ∑ [γ_i]σ_i + [δ]H(m*)`.
   - `agmBlsPoly`: explicit degree-2 polynomial `c * X^2 + (d - A1) * X - A0 ∈ Polynomial (ZMod r)`.
   - `agmBlsPoly_ne_zero`, `agmBlsPoly_natDegree_eq_two`, `agmBlsPoly_natDegree_le_two`.
   - `agm_bls_verify_iff_root`: `blsVerify bg ([x]P2) ([c]X1 + [d]P1) σ* ↔ agmBlsPoly.IsRoot x`.
   - `agm_bls_valid_secrets_card_le_two`: at most `2` secrets `x : ZMod r` satisfy verification.
   - `agm_bls_forgery_extracts_secret_and_bdh`: every accepting AGM forgery places `x` in the
     explicit size-`<= 2` root finset `(agmBlsPoly ...).roots.toFinset`, constructively determining
     `x` (checked via `[x]P2 = pk`) and yielding the exact BDH target `e([x * y]P1, [z]P2) = [x * y * z]PT`.

3. **Exact `2 / r` & `q_S * 2 / r` Rational Success Bounds**:
   - `agm_bls_single_prob_bound`: `|(valid x)| / r ≤ 2 / r` in `ℚ`.
   - `agm_bls_multi_query_card_bound` & `agm_bls_multi_query_prob_bound`: across `q_S` challenge/query
     slots (each with `c_k ≠ 0`), `|(x : ∃ k, valid_k x)| / r ≤ q_S * 2 / r` in `ℚ`.

4. **Fresh-Message Requirement (`m* ∉ {m_1, ..., m_{q_S}}`)**:
   - `agm_bls_fresh_message_soundness`: when `∀ i, msg i ≠ m*`, all queried signatures stay degree `≤ 1`
     in `x`, preserving leading coefficient `c ≠ 0`, `≤ 2` roots, and `≤ 2 / r` (and `≤ q_S * 2 / r`).
   - `agm_bls_nonfresh_replay_trivial`: when `∃ k0, msg k0 = m*`, copying `σ_{k0}` makes the BDH
     verification polynomial identically `0` and verifies for ALL `r` secrets `x ∈ ZMod r`
     (probability `1`, strictly exceeding `2 / r` for every prime `r ≥ 3`).

5. **Exact Tightness Comparison with `T-2414` Generic Bilinear-Group Bound**:
   - `ggmBilinearBound M d r = ((C(M, 2) + M) * d) / r` vs `agmSingleBound r = 2 / r` and
     `agmMultiBound qS r = (qS * 2) / r`.
   - `agm_single_strictly_tighter_than_ggm`, `agm_multi_strictly_tighter_than_ggm` (`M ≥ q_S + 2, d ≥ 2`),
     and `agm_vs_ggm_quadratic_gap` (`ggmBilinearBound (2 * q_S + 2) 2 r ≥ (q_S + 2) * agmMultiBound q_S r`).
-/

namespace AGMBLSBilinearECDLP

-- ============================================================================
-- Section 1: Prime-Order Scalar Arithmetic & Type-III Bilinear Groups
-- ============================================================================

/-- Scalar multiplication `[x]P` by `x : ZMod r` in an additive abelian group `G`. -/
def scalarMul {G : Type*} [AddCommGroup G] {r : ℕ} (P : G) (x : ZMod r) : G :=
  x.val • P

theorem scalarMul_zero {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime] (P : G) :
    scalarMul (r := r) P 0 = 0 := by
  unfold scalarMul; simp

theorem scalarMul_one {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime] (P : G) :
    scalarMul (r := r) P 1 = P := by
  unfold scalarMul; rw [ZMod.val_one r, one_nsmul]

theorem scalarMul_natCast {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    {P : G} (hord : r • P = 0) (n : ℕ) :
    scalarMul (r := r) P (n : ZMod r) = n • P := by
  unfold scalarMul
  rw [ZMod.val_natCast]
  have hdiv : r * (n / r) + n % r = n := Nat.div_add_mod n r
  have h : n • P = (r * (n / r) + n % r) • P := by rw [hdiv]
  rw [h, add_nsmul, mul_nsmul, hord, smul_zero, zero_add]

theorem scalarMul_add {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    {P : G} (hord : r • P = 0) (x y : ZMod r) :
    scalarMul P (x + y) = scalarMul P x + scalarMul P y := by
  have hxy : ((x.val + y.val : ℕ) : ZMod r) = x + y := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hxy, scalarMul_natCast hord (x.val + y.val), add_nsmul]; rfl

theorem scalarMul_neg {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    {P : G} (hord : r • P = 0) (x : ZMod r) :
    scalarMul P (-x) = -scalarMul P x := by
  have h : scalarMul P x + scalarMul P (-x) = 0 := by
    rw [← scalarMul_add hord, add_neg_cancel, scalarMul_zero]
  exact eq_neg_of_add_eq_zero_right h

theorem scalarMul_sub {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    {P : G} (hord : r • P = 0) (x y : ZMod r) :
    scalarMul P (x - y) = scalarMul P x - scalarMul P y := by
  rw [sub_eq_add_neg, scalarMul_add hord, scalarMul_neg hord, sub_eq_add_neg]

theorem scalarMul_mul {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    {P : G} (hord : r • P = 0) (x y : ZMod r) :
    scalarMul P (x * y) = scalarMul (scalarMul P y) x := by
  have hxy : ((x.val * y.val : ℕ) : ZMod r) = x * y := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hxy, scalarMul_natCast hord (x.val * y.val), mul_comm x.val y.val, mul_nsmul]; rfl

theorem scalarMul_sum {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    {P : G} (hord : r • P = 0) {ι : Type*} (S : Finset ι) (f : ι → ZMod r) :
    scalarMul P (∑ i ∈ S, f i) = ∑ i ∈ S, scalarMul P (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [scalarMul_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, scalarMul_add hord, ih]

theorem scalarMul_add_point {G : Type*} [AddCommGroup G] {r : ℕ} (A B : G) (x : ZMod r) :
    scalarMul (A + B) x = scalarMul A x + scalarMul B x := by
  unfold scalarMul; rw [smul_add]

theorem ord_add {G : Type*} [AddCommGroup G] {r : ℕ} {A B : G}
    (hA : r • A = 0) (hB : r • B = 0) : r • (A + B) = 0 := by
  rw [smul_add, hA, hB, add_zero]

theorem ord_sub {G : Type*} [AddCommGroup G] {r : ℕ} {A B : G}
    (hA : r • A = 0) (hB : r • B = 0) : r • (A - B) = 0 := by
  rw [smul_sub, hA, hB, sub_self]

theorem ord_scalarMul {G : Type*} [AddCommGroup G] {r : ℕ} {P : G}
    (hP : r • P = 0) (x : ZMod r) : r • scalarMul P x = 0 := by
  unfold scalarMul
  rw [← mul_nsmul, mul_comm, mul_nsmul, hP, smul_zero]

theorem scalarMul_eq_zero_iff {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    {D : G} (hord : r • D = 0) (hne : D ≠ 0) (x : ZMod r) :
    scalarMul D x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    by_contra hne0
    have h1 : D = 0 := by
      calc D = scalarMul D 1 := (scalarMul_one D).symm
        _ = scalarMul D (x⁻¹ * x) := by rw [inv_mul_cancel₀ hne0]
        _ = scalarMul (scalarMul D x) x⁻¹ := scalarMul_mul hord x⁻¹ x
        _ = scalarMul (0 : G) x⁻¹ := by rw [hx]
        _ = 0 := by unfold scalarMul; simp
    exact hne h1
  · intro hx; rw [hx, scalarMul_zero]

/-- Type-III prime-order bilinear group `(G1, G2, GT, e)` written additively. -/
structure BilinearGroup (G1 G2 GT : Type*) [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (r : ℕ) [Fact r.Prime] where
  P1 : G1
  P2 : G2
  PT : GT
  e : G1 → G2 → GT
  ordP1 : r • P1 = 0
  ordP2 : r • P2 = 0
  ordPT : r • PT = 0
  e_add_left : ∀ A B C, e (A + B) C = e A C + e B C
  e_add_right : ∀ A B C, e A (B + C) = e A B + e A C
  e_gen : e P1 P2 = PT
  PT_ne_zero : PT ≠ 0

namespace BilinearGroup

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
variable {r : ℕ} [Fact r.Prime] (bg : BilinearGroup G1 G2 GT r)

theorem e_zero_left (B : G2) : bg.e 0 B = 0 := by
  have h : bg.e 0 B + bg.e 0 B = bg.e 0 B + 0 := by
    rw [← bg.e_add_left, add_zero, add_zero]
  exact add_left_cancel h

theorem e_zero_right (A : G1) : bg.e A 0 = 0 := by
  have h : bg.e A 0 + bg.e A 0 = bg.e A 0 + 0 := by
    rw [← bg.e_add_right, add_zero, add_zero]
  exact add_left_cancel h

theorem e_neg_left (A : G1) (B : G2) : bg.e (-A) B = -bg.e A B := by
  have h : bg.e A B + bg.e (-A) B = 0 := by
    rw [← bg.e_add_left, add_neg_cancel, bg.e_zero_left]
  exact eq_neg_of_add_eq_zero_right h

theorem e_sub_left (A B : G1) (C : G2) : bg.e (A - B) C = bg.e A C - bg.e B C := by
  rw [sub_eq_add_neg, bg.e_add_left, bg.e_neg_left, sub_eq_add_neg]

theorem e_nsmul_left (n : ℕ) (A : G1) (B : G2) : bg.e (n • A) B = n • bg.e A B := by
  induction n with
  | zero => simp [bg.e_zero_left]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_left, ih]

theorem e_nsmul_right (n : ℕ) (A : G1) (B : G2) : bg.e A (n • B) = n • bg.e A B := by
  induction n with
  | zero => simp [bg.e_zero_right]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_right, ih]

theorem e_scalarMul_left (A : G1) (B : G2) (x : ZMod r) :
    bg.e (scalarMul A x) B = scalarMul (bg.e A B) x := by
  unfold scalarMul; exact bg.e_nsmul_left x.val A B

theorem e_scalarMul_right (A : G1) (B : G2) (x : ZMod r) :
    bg.e A (scalarMul B x) = scalarMul (bg.e A B) x := by
  unfold scalarMul; exact bg.e_nsmul_right x.val A B

theorem e_sum_left {ι : Type*} (S : Finset ι) (f : ι → G1) (B : G2) :
    bg.e (∑ i ∈ S, f i) B = ∑ i ∈ S, bg.e (f i) B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bg.e_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bg.e_add_left, ih]

theorem scalarMul_PT_inj {x y : ZMod r}
    (h : scalarMul bg.PT x = scalarMul bg.PT y) : x = y := by
  have hsub : scalarMul bg.PT (x - y) = 0 := by
    rw [scalarMul_sub bg.ordPT, h, sub_self]
  exact sub_eq_zero.mp ((scalarMul_eq_zero_iff bg.ordPT bg.PT_ne_zero (x - y)).mp hsub)

theorem scalarMul_P2_inj {x y : ZMod r}
    (h : scalarMul bg.P2 x = scalarMul bg.P2 y) : x = y := by
  have hpair : bg.e bg.P1 (scalarMul bg.P2 x) = bg.e bg.P1 (scalarMul bg.P2 y) := by rw [h]
  rw [bg.e_scalarMul_right, bg.e_scalarMul_right, bg.e_gen] at hpair
  exact bg.scalarMul_PT_inj hpair

end BilinearGroup

-- ============================================================================
-- Section 2: BLS Signature Primitives & Constructive BLS -> BDH Extraction
-- ============================================================================

section CoreBLS

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
variable {r : ℕ} [Fact r.Prime]

/-- BLS public key in `G2`: `pk = [sk]P2`. -/
def blsPk (bg : BilinearGroup G1 G2 GT r) (sk : ZMod r) : G2 :=
  scalarMul bg.P2 sk

/-- BLS signature in `G1`: `σ = [sk]M` for digest `M = H(m) ∈ G1`. -/
def blsSign (sk : ZMod r) (M : G1) : G1 :=
  scalarMul M sk

/-- BLS pairing verification equation: `e(σ, P2) = e(M, pk)`. -/
def blsVerify (bg : BilinearGroup G1 G2 GT r) (pk : G2) (M σ : G1) : Prop :=
  bg.e σ bg.P2 = bg.e M pk

/-- Exact BLS completeness. -/
theorem bls_completeness (bg : BilinearGroup G1 G2 GT r) (sk : ZMod r) (M : G1) :
    blsVerify bg (blsPk bg sk) M (blsSign sk M) := by
  unfold blsVerify blsPk blsSign
  rw [bg.e_scalarMul_left, bg.e_scalarMul_right]

/-- BLS signature uniqueness in `⟨P1⟩`. -/
theorem bls_uniqueness (bg : BilinearGroup G1 G2 GT r) (sk m s : ZMod r)
    (hv : blsVerify bg (blsPk bg sk) (scalarMul bg.P1 m) (scalarMul bg.P1 s)) :
    scalarMul bg.P1 s = blsSign sk (scalarMul bg.P1 m) := by
  unfold blsVerify blsPk at hv
  rw [bg.e_scalarMul_left, bg.e_scalarMul_right, bg.e_scalarMul_left, bg.e_gen,
    ← scalarMul_mul bg.ordPT] at hv
  have hs : s = sk * m := bg.scalarMul_PT_inj hv
  unfold blsSign
  rw [hs, scalarMul_mul bg.ordP1]

/-- Exact ROM signing-query simulation: given `(X1 = [x]P1, X2 = [x]P2)`, any programmed query
    `H(m_i) = [u]P1` is validly signed as `σ_i = [u]X1` without knowing `x`. -/
theorem bls_signing_query_sim (bg : BilinearGroup G1 G2 GT r) (x u : ZMod r) :
    blsVerify bg (blsPk bg x) (scalarMul bg.P1 u) (scalarMul (scalarMul bg.P1 x) u) := by
  unfold blsVerify blsPk
  rw [bg.e_scalarMul_left, bg.e_scalarMul_left, bg.e_scalarMul_left, bg.e_scalarMul_right]

/-- Constructive BLS forgery -> co-CDH and BDH extraction:
    Given BDH instance `(A = [a]P1, B1 = [b]P1, B2 = [b]P2, C = [c]P2)`, programmed challenge
    digest `M* = [γ]A + [δ]P1` (`γ ≠ 0`), and ANY valid forgery `σ` (`blsVerify bg B2 M* σ`),
    `W = [γ⁻¹](σ - [δ]B1)` satisfies BOTH `e(W, P2) = [a * b]PT` (co-CDH) AND
    `e(W, C) = [a * b * c]PT` (exact BDH solution!). -/
theorem bls_forgery_to_bdh (bg : BilinearGroup G1 G2 GT r) (a b c γ δ : ZMod r) (hγ : γ ≠ 0)
    (σ : G1)
    (hv : blsVerify bg (scalarMul bg.P2 b)
      (scalarMul (scalarMul bg.P1 a) γ + scalarMul bg.P1 δ) σ) :
    let W := scalarMul (σ - scalarMul (scalarMul bg.P1 b) δ) γ⁻¹
    bg.e W bg.P2 = scalarMul bg.PT (a * b) ∧
    bg.e W (scalarMul bg.P2 c) = scalarMul bg.PT (a * b * c) := by
  dsimp only
  unfold blsVerify at hv
  have h1 : bg.e (σ - scalarMul (scalarMul bg.P1 b) δ) bg.P2 =
      scalarMul bg.PT (γ * (a * b)) := by
    rw [bg.e_sub_left, hv, bg.e_add_left, bg.e_scalarMul_right, bg.e_scalarMul_right,
      bg.e_scalarMul_left, bg.e_scalarMul_left, bg.e_scalarMul_left, bg.e_scalarMul_left,
      bg.e_scalarMul_left, bg.e_gen,
      ← scalarMul_mul bg.ordPT, ← scalarMul_mul bg.ordPT,
      ← scalarMul_mul bg.ordPT, ← scalarMul_mul bg.ordPT]
    have hc1 : b * (γ * a) = γ * (a * b) := by ring
    have hc2 : b * δ = δ * b := by ring
    rw [hc1, hc2, add_sub_cancel_right]
  have hcocdh : bg.e (scalarMul (σ - scalarMul (scalarMul bg.P1 b) δ) γ⁻¹) bg.P2 =
      scalarMul bg.PT (a * b) := by
    rw [bg.e_scalarMul_left, h1, ← scalarMul_mul bg.ordPT, ← mul_assoc,
      inv_mul_cancel₀ hγ, one_mul]
  refine ⟨hcocdh, ?_⟩
  rw [bg.e_scalarMul_right, hcocdh, ← scalarMul_mul bg.ordPT, mul_comm]

/-- Exact `G1` co-CDH extraction `[γ⁻¹](σ - [δ]B1) = [a * b]P1` when `σ ∈ ⟨P1⟩`. -/
theorem bls_forgery_to_cdh_exact (bg : BilinearGroup G1 G2 GT r) (a b γ δ s : ZMod r)
    (hγ : γ ≠ 0)
    (hv : blsVerify bg (scalarMul bg.P2 b)
      (scalarMul (scalarMul bg.P1 a) γ + scalarMul bg.P1 δ) (scalarMul bg.P1 s)) :
    scalarMul (scalarMul bg.P1 s - scalarMul (scalarMul bg.P1 b) δ) γ⁻¹ =
      scalarMul bg.P1 (a * b) := by
  have hpair := (bls_forgery_to_bdh bg a b 1 γ δ hγ (scalarMul bg.P1 s) hv).1
  have hW : scalarMul (scalarMul bg.P1 s - scalarMul (scalarMul bg.P1 b) δ) γ⁻¹ =
      scalarMul bg.P1 (γ⁻¹ * (s - δ * b)) := by
    rw [← scalarMul_mul bg.ordP1, ← scalarMul_sub bg.ordP1, ← scalarMul_mul bg.ordP1]
  rw [hW] at hpair ⊢
  rw [bg.e_scalarMul_left, bg.e_gen] at hpair
  rw [bg.scalarMul_PT_inj hpair]

end CoreBLS

-- ============================================================================
-- Section 3: Exact Finite AGM Reduction & Degree-<=2 BDH Polynomial
-- ============================================================================

section AGMBLSReduction

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
variable {r : ℕ} [Fact r.Prime]

/-- Algebraic Group Model (AGM) adversary output on a fresh challenge `H(m*) = [c]X1 + [d]P1`
    after observing `P1`, `X1 = [x]P1`, `q_S` queried digests `H(m_i) = [u_i]P1`, and `q_S`
    queried signatures `σ_i = [u_i]X1`:
    `σ* = [α0]P1 + [αpk]X1 + ∑ [β_i]H(m_i) + ∑ [γ_i]σ_i + [δ]H(m*)`. -/
def agmForgeryPoint (bg : BilinearGroup G1 G2 GT r) {qS : ℕ}
    (x c d α0 αpk δ : ZMod r) (u β γ : Fin qS → ZMod r) : G1 :=
  let X1 := scalarMul bg.P1 x
  let Mstar := scalarMul X1 c + scalarMul bg.P1 d
  scalarMul bg.P1 α0 +
  scalarMul X1 αpk +
  (∑ i : Fin qS, scalarMul (scalarMul bg.P1 (u i)) (β i)) +
  (∑ i : Fin qS, scalarMul (scalarMul X1 (u i)) (γ i)) +
  scalarMul Mstar δ

/-- The exact degree-`<= 2` BDH / AGM verification polynomial in the secret `x : ZMod r`:
    `agmBlsPoly(X) = c * X^2 + (d - (αpk + ∑ γ_i * u_i + δ * c)) * X - (α0 + ∑ β_i * u_i + δ * d)`. -/
noncomputable def agmBlsPoly {qS : ℕ} (c d α0 αpk δ : ZMod r) (u β γ : Fin qS → ZMod r) :
    Polynomial (ZMod r) :=
  Polynomial.C c * Polynomial.X ^ 2 +
  Polynomial.C (d - (αpk + (∑ i : Fin qS, γ i * u i) + δ * c)) * Polynomial.X +
  Polynomial.C (-(α0 + (∑ i : Fin qS, β i * u i) + δ * d))

/-- Exact evaluation formula for `agmBlsPoly` at any secret `x : ZMod r`. -/
theorem agmBlsPoly_eval {qS : ℕ} (x c d α0 αpk δ : ZMod r) (u β γ : Fin qS → ZMod r) :
    (agmBlsPoly c d α0 αpk δ u β γ).eval x =
      (c * x + d) * x -
      (α0 + αpk * x + (∑ i : Fin qS, β i * u i) +
       (∑ i : Fin qS, γ i * (u i * x)) + δ * (c * x + d)) := by
  unfold agmBlsPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hsum : (∑ i : Fin qS, γ i * (u i * x)) = (∑ i : Fin qS, γ i * u i) * x := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [hsum]
  ring

/-- The degree-2 coefficient of `agmBlsPoly` is identically `c`. -/
theorem agmBlsPoly_coeff_two {qS : ℕ} (c d α0 αpk δ : ZMod r) (u β γ : Fin qS → ZMod r) :
    (agmBlsPoly c d α0 αpk δ u β γ).coeff 2 = c := by
  unfold agmBlsPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

/-- Every coefficient of `agmBlsPoly` of degree `k > 2` vanishes identically. -/
theorem agmBlsPoly_coeff_gt_two {qS : ℕ} (c d α0 αpk δ : ZMod r) (u β γ : Fin qS → ZMod r)
    {k : ℕ} (hk : 2 < k) :
    (agmBlsPoly c d α0 αpk δ u β γ).coeff k = 0 := by
  unfold agmBlsPoly
  have hk2 : k ≠ 2 := by omega
  have hk1 : (1 : ℕ) ≠ k := by omega
  have hk0 : k ≠ 0 := by omega
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp [hk2, hk1, hk0]

/-- `agmBlsPoly` always has `natDegree ≤ 2`. -/
theorem agmBlsPoly_natDegree_le_two {qS : ℕ} (c d α0 αpk δ : ZMod r) (u β γ : Fin qS → ZMod r) :
    (agmBlsPoly c d α0 αpk δ u β γ).natDegree ≤ 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact agmBlsPoly_coeff_gt_two c d α0 αpk δ u β γ hk

/-- Whenever the challenge embeds the secret with nonzero coefficient `c ≠ 0`, `agmBlsPoly ≠ 0`. -/
theorem agmBlsPoly_ne_zero {qS : ℕ} {c : ZMod r} (hc : c ≠ 0)
    (d α0 αpk δ : ZMod r) (u β γ : Fin qS → ZMod r) :
    agmBlsPoly c d α0 αpk δ u β γ ≠ 0 := by
  intro h0
  have h2 := congrArg (fun p : Polynomial (ZMod r) => p.coeff 2) h0
  rw [agmBlsPoly_coeff_two, Polynomial.coeff_zero] at h2
  exact hc h2

/-- For `c ≠ 0`, `agmBlsPoly` has EXACT degree `2`. -/
theorem agmBlsPoly_natDegree_eq_two {qS : ℕ} {c : ZMod r} (hc : c ≠ 0)
    (d α0 αpk δ : ZMod r) (u β γ : Fin qS → ZMod r) :
    (agmBlsPoly c d α0 αpk δ u β γ).natDegree = 2 := by
  apply le_antisymm (agmBlsPoly_natDegree_le_two c d α0 αpk δ u β γ)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [agmBlsPoly_coeff_two]
  exact hc

/-- Closed-form discrete log of `agmForgeryPoint` in `⟨P1⟩`. -/
theorem agmForgeryPoint_eq_scalarMul (bg : BilinearGroup G1 G2 GT r) {qS : ℕ}
    (x c d α0 αpk δ : ZMod r) (u β γ : Fin qS → ZMod r) :
    agmForgeryPoint bg x c d α0 αpk δ u β γ =
      scalarMul bg.P1
        (α0 + αpk * x + (∑ i : Fin qS, β i * u i) +
         (∑ i : Fin qS, γ i * (u i * x)) + δ * (c * x + d)) := by
  unfold agmForgeryPoint
  dsimp only
  have h1 : scalarMul (scalarMul bg.P1 x) αpk = scalarMul bg.P1 (αpk * x) :=
    (scalarMul_mul bg.ordP1 αpk x).symm
  have h2 : (∑ i : Fin qS, scalarMul (scalarMul bg.P1 (u i)) (β i)) =
      scalarMul bg.P1 (∑ i : Fin qS, β i * u i) := by
    rw [scalarMul_sum bg.ordP1]
    apply Finset.sum_congr rfl
    intro i _
    exact (scalarMul_mul bg.ordP1 (β i) (u i)).symm
  have h3 : (∑ i : Fin qS, scalarMul (scalarMul (scalarMul bg.P1 x) (u i)) (γ i)) =
      scalarMul bg.P1 (∑ i : Fin qS, γ i * (u i * x)) := by
    rw [scalarMul_sum bg.ordP1]
    apply Finset.sum_congr rfl
    intro i _
    rw [← scalarMul_mul bg.ordP1 (u i) x, ← scalarMul_mul bg.ordP1 (γ i) (u i * x)]
  have h4 : scalarMul (scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d) δ =
      scalarMul bg.P1 (δ * (c * x + d)) := by
    rw [← scalarMul_mul bg.ordP1 c x, ← scalarMul_add bg.ordP1, ← scalarMul_mul bg.ordP1]
  rw [h1, h2, h3, h4, ← scalarMul_add bg.ordP1, ← scalarMul_add bg.ordP1,
    ← scalarMul_add bg.ordP1, ← scalarMul_add bg.ordP1]

/-- **Exact AGM Verification-iff-Root Equivalence**:
    The AGM forgery `σ*` passes the BLS pairing check `blsVerify bg ([x]P2) ([c]X1 + [d]P1) σ*`
    IF AND ONLY IF `x` is a root of the degree-`<= 2` BDH polynomial `agmBlsPoly`! -/
theorem agm_bls_verify_iff_root (bg : BilinearGroup G1 G2 GT r) {qS : ℕ}
    (x c d α0 αpk δ : ZMod r) (u β γ : Fin qS → ZMod r) :
    blsVerify bg (blsPk bg x)
      (scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d)
      (agmForgeryPoint bg x c d α0 αpk δ u β γ) ↔
    (agmBlsPoly c d α0 αpk δ u β γ).IsRoot x := by
  unfold blsVerify blsPk Polynomial.IsRoot
  rw [agmForgeryPoint_eq_scalarMul, agmBlsPoly_eval]
  have hM : scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d = scalarMul bg.P1 (c * x + d) := by
    rw [← scalarMul_mul bg.ordP1 c x, ← scalarMul_add bg.ordP1]
  rw [hM, bg.e_scalarMul_left, bg.e_scalarMul_right, bg.e_scalarMul_left, bg.e_gen,
    ← scalarMul_mul bg.ordPT]
  constructor
  · intro hpair
    have hsc := bg.scalarMul_PT_inj hpair
    rw [mul_comm x (c * x + d)] at hsc
    exact sub_eq_zero.mpr hsc.symm
  · intro hroot
    have hsc : (c * x + d) * x =
        α0 + αpk * x + (∑ i : Fin qS, β i * u i) +
        (∑ i : Fin qS, γ i * (u i * x)) + δ * (c * x + d) := sub_eq_zero.mp hroot
    rw [← hsc, mul_comm x (c * x + d)]

/-- At most `2` roots exist for `agmBlsPoly` whenever `c ≠ 0`. -/
theorem agmBlsPoly_roots_card_le_two {qS : ℕ} {c : ZMod r} (hc : c ≠ 0)
    (d α0 αpk δ : ZMod r) (u β γ : Fin qS → ZMod r) :
    (agmBlsPoly c d α0 αpk δ u β γ).roots.toFinset.card ≤ 2 := by
  have h1 : (agmBlsPoly c d α0 αpk δ u β γ).roots.toFinset.card ≤
      (agmBlsPoly c d α0 αpk δ u β γ).roots.card :=
    Multiset.toFinset_card_le _
  have h2 : (agmBlsPoly c d α0 αpk δ u β γ).roots.card ≤
      (agmBlsPoly c d α0 αpk δ u β γ).natDegree :=
    Polynomial.card_roots' _
  rw [agmBlsPoly_natDegree_eq_two hc] at h2
  exact h1.trans h2

/-- At most `2` secret keys `x : ZMod r` can make a fixed AGM algebraic representation verify. -/
theorem agm_bls_valid_secrets_card_le_two (bg : BilinearGroup G1 G2 GT r) {qS : ℕ}
    {c : ZMod r} (hc : c ≠ 0) (d α0 αpk δ : ZMod r) (u β γ : Fin qS → ZMod r)
    [DecidablePred (fun x : ZMod r =>
      blsVerify bg (blsPk bg x)
        (scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d)
        (agmForgeryPoint bg x c d α0 αpk δ u β γ))] :
    ((Finset.univ : Finset (ZMod r)).filter (fun x =>
      blsVerify bg (blsPk bg x)
        (scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d)
        (agmForgeryPoint bg x c d α0 αpk δ u β γ))).card ≤ 2 := by
  have hsub : (Finset.univ : Finset (ZMod r)).filter (fun x =>
      blsVerify bg (blsPk bg x)
        (scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d)
        (agmForgeryPoint bg x c d α0 αpk δ u β γ)) ⊆
      (agmBlsPoly c d α0 αpk δ u β γ).roots.toFinset := by
    intro x hx
    have hv := (Finset.mem_filter.mp hx).2
    have hroot := (agm_bls_verify_iff_root bg x c d α0 αpk δ u β γ).mp hv
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (agmBlsPoly_ne_zero hc d α0 αpk δ u β γ)).mpr hroot)
  exact (Finset.card_le_card hsub).trans (agmBlsPoly_roots_card_le_two hc d α0 αpk δ u β γ)

/-- **Constructive AGM BLS Forgery -> ECDLP Secret & Exact BDH Extraction**:
    Any accepting AGM forgery with `c ≠ 0` places the secret `x` inside the explicit size-`<= 2`
    root finset `R = (agmBlsPoly ...).roots.toFinset`; testing `[cand]P2 = pk` uniquely identifies
    `x`, which directly computes the exact BDH target `e([y]P1, [z]P2)^x = [x * y * z]PT`! -/
theorem agm_bls_forgery_extracts_secret_and_bdh (bg : BilinearGroup G1 G2 GT r) {qS : ℕ}
    {x c : ZMod r} (hc : c ≠ 0) (d α0 αpk δ y z : ZMod r) (u β γ : Fin qS → ZMod r)
    (hv : blsVerify bg (blsPk bg x)
      (scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d)
      (agmForgeryPoint bg x c d α0 αpk δ u β γ)) :
    let R := (agmBlsPoly c d α0 αpk δ u β γ).roots.toFinset
    R.card ≤ 2 ∧
    x ∈ R ∧
    (∀ cand ∈ R, blsPk bg cand = blsPk bg x → cand = x) ∧
    bg.e (scalarMul (scalarMul bg.P1 y) x) (scalarMul bg.P2 z) =
      scalarMul bg.PT (x * y * z) := by
  dsimp only
  have hroot := (agm_bls_verify_iff_root bg x c d α0 αpk δ u β γ).mp hv
  have hmem : x ∈ (agmBlsPoly c d α0 αpk δ u β γ).roots.toFinset :=
    Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (agmBlsPoly_ne_zero hc d α0 αpk δ u β γ)).mpr hroot)
  refine ⟨agmBlsPoly_roots_card_le_two hc d α0 αpk δ u β γ, hmem, ?_, ?_⟩
  · intro cand _ hpk
    exact bg.scalarMul_P2_inj hpk
  · rw [bg.e_scalarMul_left, bg.e_scalarMul_left, bg.e_scalarMul_right, bg.e_gen,
      ← scalarMul_mul bg.ordPT, ← scalarMul_mul bg.ordPT, mul_assoc]

-- ============================================================================
-- Section 4: Exact `2 / r` and `q_S * 2 / r` Rational Success Bounds
-- ============================================================================

/-- Single-challenge exact rational success bound: `Pr_x[AGM forgery verifies] ≤ 2 / r`. -/
theorem agm_bls_single_prob_bound (bg : BilinearGroup G1 G2 GT r) {qS : ℕ}
    {c : ZMod r} (hc : c ≠ 0) (d α0 αpk δ : ZMod r) (u β γ : Fin qS → ZMod r)
    [DecidablePred (fun x : ZMod r =>
      blsVerify bg (blsPk bg x)
        (scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d)
        (agmForgeryPoint bg x c d α0 αpk δ u β γ))] :
    (((Finset.univ : Finset (ZMod r)).filter (fun x =>
      blsVerify bg (blsPk bg x)
        (scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d)
        (agmForgeryPoint bg x c d α0 αpk δ u β γ))).card : ℚ) / (r : ℚ) ≤
      2 / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hcard : (((Finset.univ : Finset (ZMod r)).filter (fun x =>
      blsVerify bg (blsPk bg x)
        (scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d)
        (agmForgeryPoint bg x c d α0 αpk δ u β γ))).card : ℚ) ≤ 2 := by
    exact_mod_cast agm_bls_valid_secrets_card_le_two bg hc d α0 αpk δ u β γ
  exact div_le_div_of_nonneg_right hcard (le_of_lt hrpos)

/-- Multi-query (`q_S` signing-query/challenge slots) union cardinality bound:
    at most `q_S * 2` secrets `x : ZMod r` satisfy ANY of `q_S` degree-2 AGM BDH equations. -/
theorem agm_bls_multi_query_card_bound (bg : BilinearGroup G1 G2 GT r) {qS : ℕ}
    (c d α0 αpk δ : Fin qS → ZMod r) (hc : ∀ k : Fin qS, c k ≠ 0)
    (u β γ : Fin qS → Fin qS → ZMod r)
    [DecidablePred (fun x : ZMod r => ∃ k : Fin qS,
      blsVerify bg (blsPk bg x)
        (scalarMul (scalarMul bg.P1 x) (c k) + scalarMul bg.P1 (d k))
        (agmForgeryPoint bg x (c k) (d k) (α0 k) (αpk k) (δ k) (u k) (β k) (γ k)))] :
    ((Finset.univ : Finset (ZMod r)).filter (fun x => ∃ k : Fin qS,
      blsVerify bg (blsPk bg x)
        (scalarMul (scalarMul bg.P1 x) (c k) + scalarMul bg.P1 (d k))
        (agmForgeryPoint bg x (c k) (d k) (α0 k) (αpk k) (δ k) (u k) (β k) (γ k)))).card ≤
      qS * 2 := by
  classical
  let E : Fin qS → Finset (ZMod r) := fun k =>
    (agmBlsPoly (c k) (d k) (α0 k) (αpk k) (δ k) (u k) (β k) (γ k)).roots.toFinset
  have hsub : (Finset.univ : Finset (ZMod r)).filter (fun x => ∃ k : Fin qS,
      blsVerify bg (blsPk bg x)
        (scalarMul (scalarMul bg.P1 x) (c k) + scalarMul bg.P1 (d k))
        (agmForgeryPoint bg x (c k) (d k) (α0 k) (αpk k) (δ k) (u k) (β k) (γ k))) ⊆
      (Finset.univ : Finset (Fin qS)).biUnion E := by
    intro x hx
    obtain ⟨k, hvk⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
    have hroot := (agm_bls_verify_iff_root bg x (c k) (d k) (α0 k) (αpk k) (δ k)
      (u k) (β k) (γ k)).mp hvk
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (agmBlsPoly_ne_zero (hc k) (d k) (α0 k) (αpk k) (δ k)
        (u k) (β k) (γ k))).mpr hroot)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin qS))) (t := E)
  have h3 : (∑ k : Fin qS, (E k).card) ≤ ∑ _k : Fin qS, 2 :=
    Finset.sum_le_sum (fun k _ => agmBlsPoly_roots_card_le_two (hc k) (d k) (α0 k) (αpk k) (δ k)
      (u k) (β k) (γ k))
  have h4 : (∑ _k : Fin qS, (2 : ℕ)) = qS * 2 := by simp
  exact (h1.trans h2).trans (h3.trans (le_of_eq h4))

/-- **Exact `q_S * 2 / r` Multi-Query Rational Success Bound**:
    `Pr_x[∃ k ∈ Fin qS, AGM forgery k verifies] ≤ q_S * 2 / r` in `ℚ`. -/
theorem agm_bls_multi_query_prob_bound (bg : BilinearGroup G1 G2 GT r) {qS : ℕ}
    (c d α0 αpk δ : Fin qS → ZMod r) (hc : ∀ k : Fin qS, c k ≠ 0)
    (u β γ : Fin qS → Fin qS → ZMod r)
    [DecidablePred (fun x : ZMod r => ∃ k : Fin qS,
      blsVerify bg (blsPk bg x)
        (scalarMul (scalarMul bg.P1 x) (c k) + scalarMul bg.P1 (d k))
        (agmForgeryPoint bg x (c k) (d k) (α0 k) (αpk k) (δ k) (u k) (β k) (γ k)))] :
    (((Finset.univ : Finset (ZMod r)).filter (fun x => ∃ k : Fin qS,
      blsVerify bg (blsPk bg x)
        (scalarMul (scalarMul bg.P1 x) (c k) + scalarMul bg.P1 (d k))
        (agmForgeryPoint bg x (c k) (d k) (α0 k) (αpk k) (δ k) (u k) (β k) (γ k)))).card : ℚ) /
      (r : ℚ) ≤ (qS : ℚ) * 2 / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hcard : (((Finset.univ : Finset (ZMod r)).filter (fun x => ∃ k : Fin qS,
      blsVerify bg (blsPk bg x)
        (scalarMul (scalarMul bg.P1 x) (c k) + scalarMul bg.P1 (d k))
        (agmForgeryPoint bg x (c k) (d k) (α0 k) (αpk k) (δ k) (u k) (β k) (γ k)))).card : ℚ) ≤
      (qS : ℚ) * 2 := by
    exact_mod_cast agm_bls_multi_query_card_bound bg c d α0 αpk δ hc u β γ
  exact div_le_div_of_nonneg_right hcard (le_of_lt hrpos)

-- ============================================================================
-- Section 5: Fresh-Message Requirement (`m* ∉ {m_1, ..., m_{q_S}}`)
-- ============================================================================

/-- Programmed random oracle on message space `Msg`:
    maps the target challenge message `m*` to `[c]X1 + [d]P1` and every other message `m ≠ m*`
    to `[uFun m]P1`. -/
def progOracle {Msg : Type*} [DecidableEq Msg] (bg : BilinearGroup G1 G2 GT r)
    (x c d : ZMod r) (uFun : Msg → ZMod r) (mStar m : Msg) : G1 :=
  if m = mStar then
    scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d
  else
    scalarMul bg.P1 (uFun m)

/-- Signing-oracle response on message `m`: `σ(m) = [x](H(m))`. -/
def progSignOracle {Msg : Type*} [DecidableEq Msg] (bg : BilinearGroup G1 G2 GT r)
    (x c d : ZMod r) (uFun : Msg → ZMod r) (mStar m : Msg) : G1 :=
  blsSign x (progOracle bg x c d uFun mStar m)

/-- General AGM output over the real programmed oracle (allowing queried messages `msg : Fin qS → Msg`,
    whether fresh or non-fresh). -/
def agmGeneralForgery {Msg : Type*} [DecidableEq Msg] (bg : BilinearGroup G1 G2 GT r) {qS : ℕ}
    (x c d α0 αpk δ : ZMod r) (uFun : Msg → ZMod r) (msg : Fin qS → Msg) (mStar : Msg)
    (β γ : Fin qS → ZMod r) : G1 :=
  let X1 := scalarMul bg.P1 x
  scalarMul bg.P1 α0 +
  scalarMul X1 αpk +
  (∑ i : Fin qS, scalarMul (progOracle bg x c d uFun mStar (msg i)) (β i)) +
  (∑ i : Fin qS, scalarMul (progSignOracle bg x c d uFun mStar (msg i)) (γ i)) +
  scalarMul (progOracle bg x c d uFun mStar mStar) δ

/-- **Fresh-Message Sufficiency (`∀ i, msg i ≠ m*`)**:
    When `m*` is fresh (not among the `q_S` queried messages), `agmGeneralForgery` collapses
    identically to `agmForgeryPoint`, so verification holds iff `agmBlsPoly.IsRoot x` and the
    exact `<= 2` roots / `<= 2 / r` bound holds! -/
theorem agm_bls_fresh_message_soundness {Msg : Type*} [DecidableEq Msg]
    (bg : BilinearGroup G1 G2 GT r) {qS : ℕ}
    {c : ZMod r} (hc : c ≠ 0) (d α0 αpk δ : ZMod r)
    (uFun : Msg → ZMod r) (msg : Fin qS → Msg) (mStar : Msg)
    (hfresh : ∀ i : Fin qS, msg i ≠ mStar) (β γ : Fin qS → ZMod r)
    [DecidablePred (fun x : ZMod r =>
      blsVerify bg (blsPk bg x)
        (progOracle bg x c d uFun mStar mStar)
        (agmGeneralForgery bg x c d α0 αpk δ uFun msg mStar β γ))] :
    (∀ x : ZMod r,
      agmGeneralForgery bg x c d α0 αpk δ uFun msg mStar β γ =
        agmForgeryPoint bg x c d α0 αpk δ (fun i => uFun (msg i)) β γ) ∧
    (((Finset.univ : Finset (ZMod r)).filter (fun x =>
      blsVerify bg (blsPk bg x)
        (progOracle bg x c d uFun mStar mStar)
        (agmGeneralForgery bg x c d α0 αpk δ uFun msg mStar β γ))).card : ℚ) / (r : ℚ) ≤
      2 / (r : ℚ) := by
  have heq_pt : ∀ x : ZMod r,
      agmGeneralForgery bg x c d α0 αpk δ uFun msg mStar β γ =
        agmForgeryPoint bg x c d α0 αpk δ (fun i => uFun (msg i)) β γ := by
    intro x
    unfold agmGeneralForgery agmForgeryPoint progSignOracle progOracle blsSign
    simp only [↓reduceIte]
    have h1 : (∑ i : Fin qS, scalarMul (if msg i = mStar then
        scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d
        else scalarMul bg.P1 (uFun (msg i))) (β i)) =
      ∑ i : Fin qS, scalarMul (scalarMul bg.P1 (uFun (msg i))) (β i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [hfresh i]
    have h2 : (∑ i : Fin qS, scalarMul (scalarMul (if msg i = mStar then
        scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d
        else scalarMul bg.P1 (uFun (msg i))) x) (γ i)) =
      ∑ i : Fin qS, scalarMul (scalarMul (scalarMul bg.P1 x) (uFun (msg i))) (γ i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [hfresh i, ↓reduceIte]
      rw [← scalarMul_mul bg.ordP1 x (uFun (msg i)), mul_comm x (uFun (msg i)),
        scalarMul_mul bg.ordP1 (uFun (msg i)) x]
    rw [h1, h2]
  refine ⟨heq_pt, ?_⟩
  classical
  have hfilter :
      (Finset.univ : Finset (ZMod r)).filter (fun x =>
        blsVerify bg (blsPk bg x)
          (progOracle bg x c d uFun mStar mStar)
          (agmGeneralForgery bg x c d α0 αpk δ uFun msg mStar β γ)) =
      (Finset.univ : Finset (ZMod r)).filter (fun x =>
        blsVerify bg (blsPk bg x)
          (scalarMul (scalarMul bg.P1 x) c + scalarMul bg.P1 d)
          (agmForgeryPoint bg x c d α0 αpk δ (fun i => uFun (msg i)) β γ)) := by
    ext x
    simp [heq_pt x, progOracle]
  rw [hfilter]
  exact agm_bls_single_prob_bound bg hc d α0 αpk δ (fun i => uFun (msg i)) β γ

/-- **Fresh-Message Necessity (Non-Fresh Replay Triviality)**:
    If freshness FAILS (`∃ k0 : Fin qS, msg k0 = m*`), there exists an explicit AGM algebraic
    representation (copying `γ_{k0} = 1`, all other coefficients `0`) that passes BLS verification
    for EVERY secret `x : ZMod r` (success count `= r`, probability `1`, strictly violating `2 / r`
    whenever `r ≥ 3`). -/
theorem agm_bls_nonfresh_replay_trivial {Msg : Type*} [DecidableEq Msg]
    (bg : BilinearGroup G1 G2 GT r) {qS : ℕ}
    (c d : ZMod r) (uFun : Msg → ZMod r) (msg : Fin qS → Msg) (mStar : Msg)
    (hnonfresh : ∃ k0 : Fin qS, msg k0 = mStar) :
    ∃ (α0 αpk δ : ZMod r) (β γ : Fin qS → ZMod r),
      (∀ x : ZMod r,
        blsVerify bg (blsPk bg x)
          (progOracle bg x c d uFun mStar mStar)
          (agmGeneralForgery bg x c d α0 αpk δ uFun msg mStar β γ)) ∧
      (3 ≤ r → (2 : ℚ) / (r : ℚ) < 1) := by
  obtain ⟨k0, hk0⟩ := hnonfresh
  refine ⟨0, 0, 0, fun _ => 0, fun i => if i = k0 then 1 else 0, ?_, ?_⟩
  · intro x
    have hpt : agmGeneralForgery bg x c d 0 0 0 uFun msg mStar (fun _ => 0)
        (fun i => if i = k0 then 1 else 0) =
        progSignOracle bg x c d uFun mStar mStar := by
      unfold agmGeneralForgery
      dsimp only
      rw [scalarMul_zero, scalarMul_zero, scalarMul_zero]
      have hβ0 : (∑ i : Fin qS, scalarMul (progOracle bg x c d uFun mStar (msg i)) (0 : ZMod r)) = 0 := by
        apply Finset.sum_eq_zero; intro i _; exact scalarMul_zero _
      have hγ : (∑ i : Fin qS, scalarMul (progSignOracle bg x c d uFun mStar (msg i))
          (if i = k0 then (1 : ZMod r) else 0)) =
          progSignOracle bg x c d uFun mStar (msg k0) := by
        rw [Finset.sum_eq_single k0]
        · simp [scalarMul_one]
        · intro j _ hj; simp [hj, scalarMul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ k0))
      rw [hβ0, hγ, hk0]
      abel
    rw [hpt]
    unfold progSignOracle
    exact bls_completeness bg x _
  · intro hr3
    have hrpos : (0 : ℚ) < (r : ℚ) := by
      have : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr3
      linarith
    rw [div_lt_one hrpos]
    have : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr3
    linarith

end AGMBLSReduction

-- ============================================================================
-- Section 6: Exact Tightness Comparison with T-2414 Generic Bilinear-Group Bound
-- ============================================================================

section TightnessComparison

/-- Generic Bilinear-Group (GGM) collision bound from `T-2414`:
    `((C(M, 2) + M) * d) / r` for `M` group elements and pairing polynomial degree `d`. -/
def ggmBilinearBound (M d r : ℕ) : ℚ :=
  (((Nat.choose M 2 + M : ℕ) : ℚ) * (d : ℚ)) / (r : ℚ)

/-- Single-challenge AGM BLS bound `2 / r`. -/
def agmSingleBound (r : ℕ) : ℚ := 2 / (r : ℚ)

/-- Multi-query (`q_S` signing queries) AGM BLS bound `(q_S * 2) / r`. -/
def agmMultiBound (qS r : ℕ) : ℚ := ((qS : ℚ) * 2) / (r : ℚ)

/-- Closed form: `2 * (C(M, 2) + M) = M * (M + 1)`. -/
theorem two_mul_choose_two_add (M : ℕ) :
    2 * (Nat.choose M 2 + M) = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith

/-- Single-challenge AGM bound `2 / r` is strictly tighter than the `T-2414` generic bilinear-group
    bound `((C(M, 2) + M) * d) / r` for any `M ≥ 2`, `d ≥ 1`, `r > 0`. -/
theorem agm_single_strictly_tighter_than_ggm {M d r : ℕ} (hM : 2 ≤ M) (hd : 1 ≤ d) (hr : 0 < r) :
    agmSingleBound r < ggmBilinearBound M d r := by
  unfold agmSingleBound ggmBilinearBound
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr
  apply div_lt_div_of_pos_right _ hrpos
  have h2 : 2 * (Nat.choose M 2 + M) = M * (M + 1) := two_mul_choose_two_add M
  have hge3 : 3 ≤ Nat.choose M 2 + M := by
    have : 6 ≤ M * (M + 1) := by nlinarith
    omega
  have hmul : 3 ≤ (Nat.choose M 2 + M) * d := by nlinarith
  have hq : (3 : ℚ) ≤ ((Nat.choose M 2 + M : ℕ) : ℚ) * (d : ℚ) := by exact_mod_cast hmul
  linarith

/-- Multi-query AGM bound `(q_S * 2) / r` is strictly tighter than the `T-2414` generic bilinear-group
    bound `((C(M, 2) + M) * d) / r` whenever `M ≥ q_S + 2`, `d ≥ 2`, `r > 0`
    (observing `P1, pk` and `q_S` signatures already gives `M ≥ q_S + 2`). -/
theorem agm_multi_strictly_tighter_than_ggm {qS M d r : ℕ}
    (hM : qS + 2 ≤ M) (hd : 2 ≤ d) (hr : 0 < r) :
    agmMultiBound qS r < ggmBilinearBound M d r := by
  unfold agmMultiBound ggmBilinearBound
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr
  apply div_lt_div_of_pos_right _ hrpos
  have h2 := two_mul_choose_two_add M
  have hnat : qS * 2 < (Nat.choose M 2 + M) * d := by nlinarith
  have hq : ((qS * 2 : ℕ) : ℚ) < (((Nat.choose M 2 + M) * d : ℕ) : ℚ) := by exact_mod_cast hnat
  simpa [Nat.cast_mul] using hq

/-- Explicit `Ω(q_S)` quadratic tightness gap: when `M = 2 * q_S + 2` (counting `P1, pk`, `q_S`
    message digests, and `q_S` signatures) and `d = 2`, the `T-2414` generic bilinear-group bound
    exceeds the AGM multi-query bound by a factor of at least `q_S + 2`! -/
theorem agm_vs_ggm_quadratic_gap {qS r : ℕ} (hq : 1 ≤ qS) (hr : 0 < r) :
    ((qS + 2 : ℕ) : ℚ) * agmMultiBound qS r ≤ ggmBilinearBound (2 * qS + 2) 2 r := by
  unfold agmMultiBound ggmBilinearBound
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (le_of_lt hrpos)
  have h2 := two_mul_choose_two_add (2 * qS + 2)
  have hnat : (qS + 2) * (qS * 2) ≤ (Nat.choose (2 * qS + 2) 2 + (2 * qS + 2)) * 2 := by
    nlinarith
  have hq' : (((qS + 2) * (qS * 2) : ℕ) : ℚ) ≤
      (((Nat.choose (2 * qS + 2) 2 + (2 * qS + 2)) * 2 : ℕ) : ℚ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_mul, Nat.cast_add] using hq'

end TightnessComparison

end AGMBLSBilinearECDLP
