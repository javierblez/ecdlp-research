import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# T-2446: Fiat-Shamir Transform for Sigma Protocols in the Finite Random Oracle Model —
  Exact Bellare-Neven `q_H`-Query Forking Soundness and Programmable ROM Zero-Knowledge (Lean 4)

This standalone Lean 4 + Mathlib file composes special-sound Sigma protocols over prime-order
groups (`ZMod r`, `r` prime) with the finite Random Oracle Model (`q_H` queries to `H`) to prove
both soundness (via the exact finite single-query and `q_H`-query Bellare-Neven forking lemmas)
and programmable lazy-sampling ROM zero-knowledge:

1. **Abstract Special-Sound Sigma Protocols & Concrete Prime-Order Instantiations**:
   - `SigmaProtocol Stmt Wit Com Resp r`: verification predicate and 2-transcript special soundness.
   - Prime-order `scalarMul` arithmetic (`[AddCommGroup G]`, `r • P = 0`, `P ≠ 0`), concrete
     `schnorrSigma` and `chaumPedersenSigma` completeness and 2-transcript special soundness.

2. **Finite `q_H`-Query ROM Game, Causal Prefix-Consistency, & Fiat-Shamir Completeness**:
   - `fs_completeness`, `schnorr_fs_completeness`, `cp_fs_completeness`: every honest Sigma prover
     paired with ANY random oracle `H` passes the Fiat-Shamir verifier with certainty.
   - `PrefixConsistent`: formalizes causal ROM queries so rewinding at query index `idx : Fin qH`
     with matching prefix `∀ j < idx, h1 j = h2 j` fixes identical commitments `a1 = a2`.

3. **Exact Finite Forking Lemmas & Fiat-Shamir Soundness**:
   - `cauchy_schwarz_sum_sq_rat`: exact finite Cauchy-Schwarz `|S| * ∑ f(i)^2 ≥ (∑ f(i))^2` in `ℚ`.
   - `single_query_forking_bound`: exact `frk ≥ acc * (acc - 1 / r)` in `ℚ`.
   - `bellare_neven_forking_bound`: exact full `q_H`-query Bellare-Neven (2006) finite forking
     lemma via `splice idx h1 h2`:
       `frk ≥ acc * (acc / q_H - 1 / r)` in `ℚ` for ANY `q_H ≥ 1`, ANY nonempty `[Fintype Ω]`,
       and ANY prime `r`!
   - `fs_extractor_yields_witness`: any forking event of a prefix-consistent ROM prover directly
     fires `sp.specialSound` to produce a valid witness `w` with `sp.rel x w`.
   - `fs_false_statement_soundness_bound`: for any false statement (`¬ ∃ w, sp.rel x w`), NO
     forking event can occur (`frk = 0`), forcing **`acc ≤ q_H / r`** in `ℚ`!

4. **Programmable Lazy-Sampling ROM Zero-Knowledge & Prior-Query Collision Bound**:
   - `fsRomZKEquiv`: explicit bijection between real FS-ROM `(k, e, H_rest)` and lazy-sampling
     programmable simulator `(s, e, H_rest)` where `H' = Function.update H_rest a e`.
   - `fs_rom_zk_joint_dist_eq`: exact zero statistical distance on the **joint distribution** of
     `(transcript (a, e, s), programmed oracle H)` (matching EVERY oracle point, both queried `a`
     and unqueried `a' ≠ a`!).
   - `fs_rom_programming_abort_bound`: if a distinguisher made `≤ q_D` prior queries `Q_prior`
     to `H`, the probability over uniform `(s, e) ∈ (ZMod r)^2` that simulated commitment
     `a = [s]P - [e]Q` collides with `Q_prior` (causing a programming abort) is **AT MOST `q_D / r`**!
-/

namespace FiatShamirSigmaROM

-- ============================================================================
-- Section 1: Prime-Order Group Arithmetic & Special-Sound Sigma Protocols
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

theorem scalarMul_eq_zero_iff {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    {P : G} (hord : r • P = 0) (hP : P ≠ 0) (x : ZMod r) :
    scalarMul P x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    by_contra hne
    have h1 : P = 0 := by
      calc P = scalarMul P 1 := (scalarMul_one P).symm
        _ = scalarMul P (x⁻¹ * x) := by rw [inv_mul_cancel₀ hne]
        _ = scalarMul (scalarMul P x) x⁻¹ := scalarMul_mul hord x⁻¹ x
        _ = scalarMul (0 : G) x⁻¹ := by rw [hx]
        _ = 0 := by unfold scalarMul; simp
    exact hP h1
  · intro hx; rw [hx, scalarMul_zero]

theorem scalarMul_injective {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    {P : G} (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun x : ZMod r => scalarMul P x) := by
  intro a b hab
  dsimp only at hab
  have hsub : scalarMul P (a - b) = 0 := by
    rw [scalarMul_sub hord, hab, sub_self]
  exact sub_eq_zero.mp ((scalarMul_eq_zero_iff hord hP (a - b)).mp hsub)

/-- Abstract 3-move special-sound Sigma protocol with challenge space `ZMod r`. -/
structure SigmaProtocol (Stmt Wit Com Resp : Type*) (r : ℕ) [Fact r.Prime] where
  rel : Stmt → Wit → Prop
  verify : Stmt → Com → ZMod r → Resp → Prop
  specialSound : ∀ x a e1 e2 s1 s2,
    e1 ≠ e2 → verify x a e1 s1 → verify x a e2 s2 → ∃ w, rel x w

/-- Concrete prime-order Schnorr Sigma protocol over any `[AddCommGroup G]` with `r • P = 0`.
    Statements are prime-order targets `Q : {Q : G // r • Q = 0}`! -/
def schnorrSigma {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (P : G) (hordP : r • P = 0) :
    SigmaProtocol {Q : G // r • Q = 0} (ZMod r) G (ZMod r) r where
  rel Q w := scalarMul P w = Q.1
  verify Q R e s := scalarMul P s = R + scalarMul Q.1 e
  specialSound Q R e1 e2 s1 s2 hne h1 h2 := by
    refine ⟨(s1 - s2) * (e1 - e2)⁻¹, ?_⟩
    have hde : e1 - e2 ≠ 0 := sub_ne_zero.mpr hne
    have hsub : scalarMul P (s1 - s2) = scalarMul Q.1 (e1 - e2) := by
      rw [scalarMul_sub hordP, scalarMul_sub Q.2, h1, h2]; abel
    calc
      scalarMul P ((s1 - s2) * (e1 - e2)⁻¹)
        = scalarMul P ((e1 - e2)⁻¹ * (s1 - s2)) := by rw [mul_comm]
      _ = scalarMul (scalarMul P (s1 - s2)) (e1 - e2)⁻¹ := scalarMul_mul hordP _ _
      _ = scalarMul (scalarMul Q.1 (e1 - e2)) (e1 - e2)⁻¹ := by rw [hsub]
      _ = scalarMul Q.1 ((e1 - e2)⁻¹ * (e1 - e2)) := (scalarMul_mul Q.2 _ _).symm
      _ = scalarMul Q.1 1 := by rw [inv_mul_cancel₀ hde]
      _ = Q.1 := scalarMul_one Q.1

/-- Concrete prime-order Chaum-Pedersen DDH Sigma protocol. -/
def chaumPedersenSigma {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (P : G) (hordP : r • P = 0) :
    SigmaProtocol
      ({X : G // r • X = 0} × {Y : G // r • Y = 0} × {Z : G // r • Z = 0})
      (ZMod r) (G × G) (ZMod r) r where
  rel st w := scalarMul P w = st.1.1 ∧ scalarMul st.2.1.1 w = st.2.2.1
  verify st AB e s :=
    scalarMul P s = AB.1 + scalarMul st.1.1 e ∧
    scalarMul st.2.1.1 s = AB.2 + scalarMul st.2.2.1 e
  specialSound st AB e1 e2 s1 s2 hne h1 h2 := by
    refine ⟨(s1 - s2) * (e1 - e2)⁻¹, ?_, ?_⟩
    · have hde : e1 - e2 ≠ 0 := sub_ne_zero.mpr hne
      have hsub : scalarMul P (s1 - s2) = scalarMul st.1.1 (e1 - e2) := by
        rw [scalarMul_sub hordP, scalarMul_sub st.1.2, h1.1, h2.1]; abel
      calc
        scalarMul P ((s1 - s2) * (e1 - e2)⁻¹)
          = scalarMul P ((e1 - e2)⁻¹ * (s1 - s2)) := by rw [mul_comm]
        _ = scalarMul (scalarMul P (s1 - s2)) (e1 - e2)⁻¹ := scalarMul_mul hordP _ _
        _ = scalarMul (scalarMul st.1.1 (e1 - e2)) (e1 - e2)⁻¹ := by rw [hsub]
        _ = scalarMul st.1.1 ((e1 - e2)⁻¹ * (e1 - e2)) := (scalarMul_mul st.1.2 _ _).symm
        _ = scalarMul st.1.1 1 := by rw [inv_mul_cancel₀ hde]
        _ = st.1.1 := scalarMul_one _
    · have hde : e1 - e2 ≠ 0 := sub_ne_zero.mpr hne
      have hsub : scalarMul st.2.1.1 (s1 - s2) = scalarMul st.2.2.1 (e1 - e2) := by
        rw [scalarMul_sub st.2.1.2, scalarMul_sub st.2.2.2, h1.2, h2.2]; abel
      calc
        scalarMul st.2.1.1 ((s1 - s2) * (e1 - e2)⁻¹)
          = scalarMul st.2.1.1 ((e1 - e2)⁻¹ * (s1 - s2)) := by rw [mul_comm]
        _ = scalarMul (scalarMul st.2.1.1 (s1 - s2)) (e1 - e2)⁻¹ := scalarMul_mul st.2.1.2 _ _
        _ = scalarMul (scalarMul st.2.2.1 (e1 - e2)) (e1 - e2)⁻¹ := by rw [hsub]
        _ = scalarMul st.2.2.1 ((e1 - e2)⁻¹ * (e1 - e2)) := (scalarMul_mul st.2.2.2 _ _).symm
        _ = scalarMul st.2.2.1 1 := by rw [inv_mul_cancel₀ hde]
        _ = st.2.2.1 := scalarMul_one _

-- ============================================================================
-- Section 2: Fiat-Shamir Verifier & Completeness in the Random Oracle Model
-- ============================================================================

section FiatShamirCompleteness

/-- Fiat-Shamir non-interactive verification predicate under random oracle `H : Com → ZMod r`. -/
def fsVerify {Stmt Wit Com Resp : Type*} {r : ℕ} [Fact r.Prime]
    (sp : SigmaProtocol Stmt Wit Com Resp r) (H : Com → ZMod r)
    (x : Stmt) (π : Com × Resp) : Prop :=
  sp.verify x π.1 (H π.1) π.2

/-- **Generic Fiat-Shamir Completeness**:
    If an honest interactive Sigma prover `(prove1, prove2)` satisfies interactive completeness
    for all challenges `e : ZMod r`, then the Fiat-Shamir transform `(a = prove1 x w k,
    s = prove2 x w k (H a))` passes `fsVerify` under EVERY random oracle `H : Com → ZMod r`! -/
theorem fs_completeness {Stmt Wit Com Resp Rand : Type*} {r : ℕ} [Fact r.Prime]
    (sp : SigmaProtocol Stmt Wit Com Resp r)
    (prove1 : Stmt → Wit → Rand → Com)
    (prove2 : Stmt → Wit → Rand → ZMod r → Resp)
    (hcomp : ∀ x w k e, sp.rel x w → sp.verify x (prove1 x w k) e (prove2 x w k e))
    (H : Com → ZMod r) (x : Stmt) (w : Wit) (k : Rand) (hrel : sp.rel x w) :
    fsVerify sp H x (prove1 x w k, prove2 x w k (H (prove1 x w k))) :=
  hcomp x w k (H (prove1 x w k)) hrel

/-- Concrete Fiat-Shamir completeness for prime-order Schnorr signatures under ANY oracle `H`. -/
theorem schnorr_fs_completeness {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (P : G) (hordP : r • P = 0) (H : G → ZMod r) (w k : ZMod r) :
    let Q : {Q : G // r • Q = 0} :=
      ⟨scalarMul P w, by unfold scalarMul; rw [← mul_nsmul, mul_comm, mul_nsmul, hordP, smul_zero]⟩
    let R := scalarMul P k
    let s := k + H R * w
    fsVerify (schnorrSigma P hordP) H Q (R, s) := by
  dsimp only [fsVerify, schnorrSigma]
  rw [scalarMul_add hordP, scalarMul_mul hordP]

/-- Concrete Fiat-Shamir completeness for prime-order Chaum-Pedersen NIZK proofs under ANY oracle `H`. -/
theorem cp_fs_completeness {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (P Y : G) (hordP : r • P = 0) (hordY : r • Y = 0)
    (H : G × G → ZMod r) (w k : ZMod r) :
    let X : {Q : G // r • Q = 0} :=
      ⟨scalarMul P w, by unfold scalarMul; rw [← mul_nsmul, mul_comm, mul_nsmul, hordP, smul_zero]⟩
    let Y' : {Q : G // r • Q = 0} := ⟨Y, hordY⟩
    let Z : {Q : G // r • Q = 0} :=
      ⟨scalarMul Y w, by unfold scalarMul; rw [← mul_nsmul, mul_comm, mul_nsmul, hordY, smul_zero]⟩
    let AB := (scalarMul P k, scalarMul Y k)
    let s := k + H AB * w
    fsVerify (chaumPedersenSigma P hordP) H (X, Y', Z) (AB, s) := by
  dsimp only [fsVerify, chaumPedersenSigma]
  constructor
  · rw [scalarMul_add hordP, scalarMul_mul hordP]
  · rw [scalarMul_add hordY, scalarMul_mul hordY]

end FiatShamirCompleteness

-- ============================================================================
-- Section 3: Exact Finite Forking Lemmas (Single-Query & Bellare-Neven `q_H`-Query)
-- ============================================================================

section ForkingLemmas

/-- Finite Cauchy-Schwarz inequality over `ℚ`:
    `(∑ i ∈ S, f i)^2 ≤ S.card * ∑ i ∈ S, (f i)^2`. -/
theorem cauchy_schwarz_sum_sq_rat {ι : Type*} (S : Finset ι) (f : ι → ℚ) :
    (∑ i ∈ S, f i) ^ 2 ≤ (S.card : ℚ) * ∑ i ∈ S, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hexp :
      (∑ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2) =
      2 * ((S.card : ℚ) * (∑ i ∈ S, (f i) ^ 2) - (∑ i ∈ S, f i) ^ 2) := by
    have h1 : ∀ i ∈ S, (∑ j ∈ S, (f i - f j) ^ 2) =
        (S.card : ℚ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ S, f j) + ∑ j ∈ S, (f j) ^ 2 := by
      intro i _
      have hsub : ∀ j ∈ S, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := by
        intro j _; ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ i ∈ S, 2 * f i * ∑ j ∈ S, f j) = 2 * (∑ i ∈ S, f i) ^ 2 := by
      have hrew : ∀ i ∈ S, 2 * f i * (∑ j ∈ S, f j) = f i * (2 * ∑ j ∈ S, f j) := by
        intro i _; ring
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
      ring
    rw [hmid]
    ring
  linarith

/-- **Single-Query Exact Finite Forking Lemma (`frk ≥ acc * (acc - 1 / r)`)**:
    For ANY nonempty finite randomness space `Ω`, prime `r`, and acceptance predicate
    `acc : Ω → ZMod r → Bool`, the single-query forking probability
    `Pr_{ω, e1, e2}[acc ω e1 ∧ acc ω e2 ∧ e1 ≠ e2]` satisfies `frk ≥ p * (p - 1 / r)` in `ℚ`! -/
theorem single_query_forking_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] {r : ℕ} [Fact r.Prime]
    (acc : Ω → ZMod r → Bool) :
    let N : ℚ := (Fintype.card Ω : ℚ) * (r : ℚ)
    let p : ℚ := ((Finset.univ.filter (fun u : Ω × ZMod r => acc u.1 u.2 = true)).card : ℚ) / N
    let frk : ℚ :=
      ((Finset.univ.filter (fun t : Ω × ZMod r × ZMod r =>
        acc t.1 t.2.1 = true ∧ acc t.1 t.2.2 = true ∧ t.2.1 ≠ t.2.2)).card : ℚ) /
        ((Fintype.card Ω : ℚ) * (r : ℚ) ^ 2)
    p * (p - 1 / (r : ℚ)) ≤ frk := by
  intro N p frk
  have hΩpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  let row : Ω → ℕ := fun ω => (Finset.univ.filter (fun e : ZMod r => acc ω e = true)).card
  have hsum_acc :
      (Finset.univ.filter (fun u : Ω × ZMod r => acc u.1 u.2 = true)).card =
      ∑ ω : Ω, row ω := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro ω _
    refine Finset.card_bij (fun u _ => u.2) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [← hu.2]; exact hu.1
    · intro a ha b hb heq
      simp only [Finset.mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) heq
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨(ω, e), by simp [he], rfl⟩
  have hsum_frk :
      ((Finset.univ.filter (fun t : Ω × ZMod r × ZMod r =>
        acc t.1 t.2.1 = true ∧ acc t.1 t.2.2 = true ∧ t.2.1 ≠ t.2.2)).card : ℚ) =
      ∑ ω : Ω, ((row ω : ℚ) ^ 2 - (row ω : ℚ)) := by
    have hnat :
        (Finset.univ.filter (fun t : Ω × ZMod r × ZMod r =>
          acc t.1 t.2.1 = true ∧ acc t.1 t.2.2 = true ∧ t.2.1 ≠ t.2.2)).card +
        (∑ ω : Ω, row ω) = ∑ ω : Ω, (row ω) * (row ω) := by
      have htot :
          (Finset.univ.filter (fun t : Ω × ZMod r × ZMod r =>
            acc t.1 t.2.1 = true ∧ acc t.1 t.2.2 = true)).card =
          ∑ ω : Ω, row ω * row ω := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro ω _
        let Rω := Finset.univ.filter (fun e : ZMod r => acc ω e = true)
        have hbij : ((Finset.univ.filter (fun t : Ω × ZMod r × ZMod r =>
            acc t.1 t.2.1 = true ∧ acc t.1 t.2.2 = true)).filter (fun t => t.1 = ω)).card =
            (Rω ×ˢ Rω).card := by
          refine Finset.card_bij (fun t _ => (t.2.1, t.2.2)) ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            rw [Finset.mem_product]
            simp only [Rω, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← ht.2]; exact ht.1
          · intro a ha b hb heq
            simp only [Finset.mem_filter] at ha hb
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext (ha.2.trans hb.2.symm) (Prod.ext heq.1 heq.2)
          · intro p hp
            rw [Finset.mem_product] at hp
            simp only [Rω, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨(ω, p.1, p.2), by simp [hp], rfl⟩
        rw [hbij, Finset.card_product]
      have hdiag :
          (Finset.univ.filter (fun t : Ω × ZMod r × ZMod r =>
            acc t.1 t.2.1 = true ∧ acc t.1 t.2.2 = true ∧ t.2.1 = t.2.2)).card =
          ∑ ω : Ω, row ω := by
        rw [← hsum_acc]
        refine Finset.card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ht.1
        · intro a ha b hb heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1 (Prod.ext heq.2 (ha.2.2.symm.trans (heq.2.trans hb.2.2)))
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact ⟨(u.1, u.2, u.2), by simp [hu], rfl⟩
      have hpart :
          (Finset.univ.filter (fun t : Ω × ZMod r × ZMod r =>
            acc t.1 t.2.1 = true ∧ acc t.1 t.2.2 = true ∧ t.2.1 ≠ t.2.2)).card +
          (Finset.univ.filter (fun t : Ω × ZMod r × ZMod r =>
            acc t.1 t.2.1 = true ∧ acc t.1 t.2.2 = true ∧ t.2.1 = t.2.2)).card =
          (Finset.univ.filter (fun t : Ω × ZMod r × ZMod r =>
            acc t.1 t.2.1 = true ∧ acc t.1 t.2.2 = true)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        · rw [Finset.disjoint_left]; intro t h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact h1.2.2.2 h2.2.2.2
      omega
    have hq : (((Finset.univ.filter (fun t : Ω × ZMod r × ZMod r =>
          acc t.1 t.2.1 = true ∧ acc t.1 t.2.2 = true ∧ t.2.1 ≠ t.2.2)).card : ℚ) +
        ∑ ω : Ω, (row ω : ℚ)) = ∑ ω : Ω, (row ω : ℚ) ^ 2 := by
      have := congrArg (fun m : ℕ => (m : ℚ)) hnat
      push_cast at this
      simpa [sq] using this
    rw [Finset.sum_sub_distrib]
    linarith
  have hcs := cauchy_schwarz_sum_sq_rat (Finset.univ : Finset Ω) (fun ω => (row ω : ℚ))
  simp only [Finset.card_univ] at hcs
  have hS_eq : (∑ ω : Ω, (row ω : ℚ)) = p * N := by
    have hN0 : N ≠ 0 := ne_of_gt (mul_pos hΩpos hrpos)
    unfold p
    rw [div_mul_cancel₀ _ hN0, hsum_acc]
    push_cast; rfl
  have hfrk_eq :
      frk * ((Fintype.card Ω : ℚ) * (r : ℚ) ^ 2) =
      ∑ ω : Ω, ((row ω : ℚ) ^ 2 - (row ω : ℚ)) := by
    have hd0 : (Fintype.card Ω : ℚ) * (r : ℚ) ^ 2 ≠ 0 := ne_of_gt (mul_pos hΩpos (pow_pos hrpos 2))
    unfold frk
    rw [div_mul_cancel₀ _ hd0, hsum_frk]
  have hnum : (p * (p - 1 / (r : ℚ))) * ((Fintype.card Ω : ℚ) * (r : ℚ) ^ 2) ≤
      frk * ((Fintype.card Ω : ℚ) * (r : ℚ) ^ 2) := by
    rw [hfrk_eq, Finset.sum_sub_distrib]
    have h1 : (p * N) ^ 2 ≤ (Fintype.card Ω : ℚ) * ∑ ω : Ω, (row ω : ℚ) ^ 2 := by
      rwa [← hS_eq]
    have hΩ0 : (Fintype.card Ω : ℚ) ≠ 0 := ne_of_gt hΩpos
    have hr0 : (r : ℚ) ≠ 0 := ne_of_gt hrpos
    have hsq_ge : (p * N) ^ 2 / (Fintype.card Ω : ℚ) ≤ ∑ ω : Ω, (row ω : ℚ) ^ 2 :=
      (div_le_iff₀ hΩpos).mpr (by linarith)
    have hident : (p * (p - 1 / (r : ℚ))) * ((Fintype.card Ω : ℚ) * (r : ℚ) ^ 2) =
        (p * N) ^ 2 / (Fintype.card Ω : ℚ) - p * N := by
      unfold N
      field_simp [hΩ0, hr0]
    linarith
  exact le_of_mul_le_mul_right hnum (mul_pos hΩpos (pow_pos hrpos 2))

/-- Splice two `q_H`-query random oracle tables `h1, h2 : Fin qH → ZMod r` at index `idx`:
    keeps `h1` strictly before `idx` (`j < idx`) and switches to fresh independent `h2` on `j ≥ idx`! -/
def splice {r qH : ℕ} (idx : Fin qH) (h1 h2 : Fin qH → ZMod r) : Fin qH → ZMod r :=
  fun j => if j < idx then h1 j else h2 j

/-- Mask keeping ONLY the prefix `< idx` (zeroing coordinates `≥ idx`). -/
def prefixMask {r qH : ℕ} (idx : Fin qH) (h : Fin qH → ZMod r) : Fin qH → ZMod r :=
  fun j => if j < idx then h j else 0

/-- Mask keeping ONLY the suffix `≥ idx` (zeroing coordinates `< idx`). -/
def suffixMask {r qH : ℕ} (idx : Fin qH) (h : Fin qH → ZMod r) : Fin qH → ZMod r :=
  fun j => if j < idx then 0 else h j

theorem splice_eq_add_masks {r qH : ℕ} (idx : Fin qH) (h1 h2 : Fin qH → ZMod r) :
    splice idx h1 h2 = fun j => prefixMask idx h1 j + suffixMask idx h2 j := by
  funext j
  unfold splice prefixMask suffixMask
  split_ifs <;> simp

theorem prefixMask_eq_iff {r qH : ℕ} (idx : Fin qH) (h1 h2 : Fin qH → ZMod r) :
    prefixMask idx h1 = prefixMask idx h2 ↔ ∀ j : Fin qH, j < idx → h1 j = h2 j := by
  constructor
  · intro heq j hj
    have h := congrFun heq j
    simpa [prefixMask, hj] using h
  · intro hall
    funext j
    unfold prefixMask
    split_ifs with hj
    · exact hall j hj
    · rfl

theorem prefixMask_splice {r qH : ℕ} (idx : Fin qH) (h1 h2 : Fin qH → ZMod r) :
    prefixMask idx (splice idx h1 h2) = prefixMask idx h1 := by
  rw [prefixMask_eq_iff]
  intro j hj
  simp [splice, hj]

/-- Cardinality of the set of all distinct prefix masks `< idx` is `r ^ idx.1`. -/
theorem card_image_prefixMask {r qH : ℕ} [Fact r.Prime] (idx : Fin qH) :
    ((Finset.univ : Finset (Fin qH → ZMod r)).image (prefixMask idx)).card = r ^ idx.1 := by
  let Pre := {j : Fin qH // j.1 < idx.1}
  have hcardPre : Fintype.card Pre = idx.1 := by
    have hbij : (Finset.univ : Finset Pre).card = (Finset.univ : Finset (Fin idx.1)).card := by
      refine Finset.card_bij (fun j _ => ⟨j.1.1, j.2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ heq
        exact Subtype.ext (Fin.ext (Fin.mk.inj heq))
      · intro k _
        exact ⟨⟨⟨k.1, lt_trans k.2 idx.2⟩, k.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simpa using hbij
  have hbij :
      ((Finset.univ : Finset (Fin qH → ZMod r)).image (prefixMask idx)).card =
      (Finset.univ : Finset (Pre → ZMod r)).card := by
    refine Finset.card_bij (fun p _ => fun j : Pre => p j.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨h1, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨h2, _, rfl⟩ := Finset.mem_image.mp hp2
      rw [prefixMask_eq_iff]
      intro j hj
      have hj' := congrFun heq ⟨j, hj⟩
      simpa [prefixMask, hj] using hj'
    · intro f _
      let h : Fin qH → ZMod r := fun j => if hj : j.1 < idx.1 then f ⟨j, hj⟩ else 0
      refine ⟨prefixMask idx h, Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩, ?_⟩
      funext ⟨j, hj⟩
      have hj' : j < idx := hj
      simp [prefixMask, h, hj']
  rw [hbij, Finset.card_univ, Fintype.card_fun, ZMod.card, hcardPre]

/-- For fixed prefix `p` and fixed `idx`-th value `e`, the number of tables `h : Fin qH → ZMod r`
    with `prefixMask idx h = p` and `h idx = e` is at most `r ^ (qH - 1 - idx.1)` (in fact equal!). -/
theorem card_tables_fixed_prefix_and_idx {r qH : ℕ} [Fact r.Prime] (idx : Fin qH)
    (p : Fin qH → ZMod r) (e : ZMod r) :
    ((Finset.univ : Finset (Fin qH → ZMod r)).filter
      (fun h => prefixMask idx h = p ∧ h idx = e)).card ≤ r ^ (qH - 1 - idx.1) := by
  let Tail := {j : Fin qH // idx.1 < j.1}
  have hcardTail : Fintype.card Tail = qH - 1 - idx.1 := by
    have hbij : (Finset.univ : Finset Tail).card = (Finset.univ : Finset (Fin (qH - 1 - idx.1))).card := by
      refine Finset.card_bij (fun j _ => ⟨j.1.1 - (idx.1 + 1), by have := j.1.2; have := j.2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ heq
        have hv := Fin.mk.inj heq
        have ha := a.2; have hb := b.2
        exact Subtype.ext (Fin.ext (by omega))
      · intro k _
        refine ⟨⟨⟨idx.1 + 1 + k.1, by have := k.2; have := idx.2; omega⟩, by dsimp; omega⟩,
          Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    simpa using hbij
  have hle :
      ((Finset.univ : Finset (Fin qH → ZMod r)).filter
        (fun h => prefixMask idx h = p ∧ h idx = e)).card ≤
      (Finset.univ : Finset (Tail → ZMod r)).card := by
    refine Finset.card_le_card_of_injOn (fun h => fun j : Tail => h j.1)
      (fun _ _ => Finset.mem_univ _) ?_
    intro h1 hh1 h2 hh2 heq
    have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp hh1)).2
    have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp hh2)).2
    funext j
    rcases lt_trichotomy j idx with hlt | rfl | hgt
    · exact ((prefixMask_eq_iff idx h1 h2).mp (h1'.1.trans h2'.1.symm)) j hlt
    · exact h1'.2.trans h2'.2.symm
    · exact congrFun heq ⟨j, hgt⟩
  simpa [Finset.card_univ, Fintype.card_fun, ZMod.card, hcardTail] using hle

/-- **Per-Index Forking Inequality via `splice idx h1 h2`**:
    For fixed query index `idx : Fin qH`, let `acc_idx` be the probability that `I ω h = some idx`,
    and `frk_idx` be the probability over independent `(ω, h1, h2)` that
    `I ω h1 = some idx ∧ I ω (splice idx h1 h2) = some idx ∧ h1 idx ≠ h2 idx`.
    Then **`acc_idx ^ 2 - acc_idx / r ≤ frk_idx`** in `ℚ`! -/
theorem bellare_neven_per_index_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {r qH : ℕ} [Fact r.Prime]
    (I : Ω → (Fin qH → ZMod r) → Option (Fin qH)) (idx : Fin qH) :
    let N : ℚ := (Fintype.card Ω : ℚ) * (r : ℚ) ^ qH
    let acc_i : ℚ :=
      ((Finset.univ.filter (fun u : Ω × (Fin qH → ZMod r) => I u.1 u.2 = some idx)).card : ℚ) / N
    let frk_i : ℚ :=
      ((Finset.univ.filter (fun t : Ω × (Fin qH → ZMod r) × (Fin qH → ZMod r) =>
        I t.1 t.2.1 = some idx ∧
        I t.1 (splice idx t.2.1 t.2.2) = some idx ∧
        t.2.1 idx ≠ t.2.2 idx)).card : ℚ) /
      ((Fintype.card Ω : ℚ) * (r : ℚ) ^ (2 * qH))
    acc_i ^ 2 - acc_i / (r : ℚ) ≤ frk_i := by
  intro N acc_i frk_i
  have hΩpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  let Pset := (Finset.univ : Finset (Fin qH → ZMod r)).image (prefixMask idx)
  have hPcard : Pset.card = r ^ idx.1 := card_image_prefixMask idx
  let S_i := Finset.univ.filter (fun u : Ω × (Fin qH → ZMod r) => I u.1 u.2 = some idx)
  let row : Ω × (Fin qH → ZMod r) → ℕ := fun wp =>
    (Finset.univ.filter (fun h : Fin qH → ZMod r =>
      prefixMask idx h = wp.2 ∧ I wp.1 h = some idx)).card
  let rowE : Ω × (Fin qH → ZMod r) → ZMod r → ℕ := fun wp e =>
    (Finset.univ.filter (fun h : Fin qH → ZMod r =>
      prefixMask idx h = wp.2 ∧ h idx = e ∧ I wp.1 h = some idx)).card
  -- 1. Sum of row(ω, p) over Ω × Pset equals S_i.card
  have hsum_row : (∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset, row wp) = S_i.card := by
    have hfib : S_i.card =
        ∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset,
          (S_i.filter (fun u => (u.1, prefixMask idx u.2) = wp)).card :=
      Finset.card_eq_sum_card_fiberwise
        (f := fun u : Ω × (Fin qH → ZMod r) => (u.1, prefixMask idx u.2))
        (fun u _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨u.2, Finset.mem_univ _, rfl⟩⟩)
    rw [hfib]
    apply Finset.sum_congr rfl
    rintro ⟨ω, p⟩ _
    symm
    refine Finset.card_bij (fun u _ => u.2) ?_ ?_ ?_
    · intro u hu
      simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hu ⊢
      exact ⟨hu.2.2, hu.2.1 ▸ hu.1⟩
    · intro a ha b hb heq
      simp only [Finset.mem_filter, Prod.mk.injEq] at ha hb
      exact Prod.ext (ha.2.1.trans hb.2.1.symm) heq
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      exact ⟨(ω, h), by simp [S_i, hh], rfl⟩
  -- 2. For every (ω, p) ∈ Ω × Pset, row(ω, p) = ∑ e, rowE(ω, p, e) and rowE ≤ r^(qH - 1 - idx.1)
  have hsum_rowE : ∀ wp, (∑ e : ZMod r, rowE wp e) = row wp := by
    intro wp
    let Rw := Finset.univ.filter (fun h : Fin qH → ZMod r => prefixMask idx h = wp.2 ∧ I wp.1 h = some idx)
    have hfib : Rw.card = ∑ e : ZMod r, (Rw.filter (fun h => h idx = e)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun h : Fin qH → ZMod r => h idx) (fun _ _ => Finset.mem_univ _)
    change (∑ e : ZMod r, rowE wp e) = Rw.card
    rw [hfib]
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [rowE]
    congr 1; ext h
    simp only [Rw, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hrowE_le : ∀ wp e, rowE wp e ≤ r ^ (qH - 1 - idx.1) := by
    intro wp e
    have hsub : Finset.univ.filter (fun h : Fin qH → ZMod r =>
        prefixMask idx h = wp.2 ∧ h idx = e ∧ I wp.1 h = some idx) ⊆
      Finset.univ.filter (fun h : Fin qH → ZMod r => prefixMask idx h = wp.2 ∧ h idx = e) := by
      intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact ⟨hh.1, hh.2.1⟩
    exact (Finset.card_le_card hsub).trans (card_tables_fixed_prefix_and_idx idx wp.2 e)
  -- 3. Count all spliced pairs (ω, h1, h2) with both accepting vs same-idx vs distinct-idx!
  let F_all := Finset.univ.filter (fun t : Ω × (Fin qH → ZMod r) × (Fin qH → ZMod r) =>
    I t.1 t.2.1 = some idx ∧ I t.1 (splice idx t.2.1 t.2.2) = some idx)
  let F_eq := Finset.univ.filter (fun t : Ω × (Fin qH → ZMod r) × (Fin qH → ZMod r) =>
    I t.1 t.2.1 = some idx ∧ I t.1 (splice idx t.2.1 t.2.2) = some idx ∧ t.2.1 idx = t.2.2 idx)
  let F_ne := Finset.univ.filter (fun t : Ω × (Fin qH → ZMod r) × (Fin qH → ZMod r) =>
    I t.1 t.2.1 = some idx ∧ I t.1 (splice idx t.2.1 t.2.2) = some idx ∧ t.2.1 idx ≠ t.2.2 idx)
  have hFpart : F_ne.card + F_eq.card = F_all.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t; simp only [F_ne, F_eq, F_all, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]; intro t h1 h2
      simp only [F_ne, F_eq, Finset.mem_filter] at h1 h2
      exact h1.2.2.2 h2.2.2.2
  -- Key bijection: h2 is uniquely determined by (prefixMask idx h2 ∈ Pset, splice idx h1 h2)!
  have hF_all_card : F_all.card = r ^ idx.1 * ∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset, row wp * row wp := by
    rw [Finset.mul_sum, ← hPcard]
    have hfib : F_all.card =
        ∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset,
          (F_all.filter (fun t => (t.1, prefixMask idx t.2.1) = wp)).card :=
      Finset.card_eq_sum_card_fiberwise
        (f := fun t : Ω × (Fin qH → ZMod r) × (Fin qH → ZMod r) => (t.1, prefixMask idx t.2.1))
        (fun t _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨t.2.1, Finset.mem_univ _, rfl⟩⟩)
    rw [hfib]
    apply Finset.sum_congr rfl
    rintro ⟨ω, p⟩ _
    let Rwp := Finset.univ.filter (fun h : Fin qH → ZMod r => prefixMask idx h = p ∧ I ω h = some idx)
    have hbij :
        (F_all.filter (fun t => (t.1, prefixMask idx t.2.1) = (ω, p))).card =
        (Pset ×ˢ (Rwp ×ˢ Rwp)).card := by
      refine Finset.card_bij
        (fun t _ => (prefixMask idx t.2.2, (t.2.1, splice idx t.2.1 t.2.2))) ?_ ?_ ?_
      · intro t ht
        simp only [F_all, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at ht
        refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨t.2.2, Finset.mem_univ _, rfl⟩,
          Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · simp only [Rwp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ht.2.2, ht.2.1 ▸ ht.1.1⟩
        · simp only [Rwp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(prefixMask_splice idx t.2.1 t.2.2).trans ht.2.2, ht.2.1 ▸ ht.1.2⟩
      · intro a ha b hb heq
        simp only [Finset.mem_filter, Prod.mk.injEq] at ha hb heq
        have hω : a.1 = b.1 := ha.2.1.trans hb.2.1.symm
        have hh1 : a.2.1 = b.2.1 := heq.2.1
        have hh2 : a.2.2 = b.2.2 := by
          funext j
          by_cases hj : j < idx
          · exact ((prefixMask_eq_iff idx a.2.2 b.2.2).mp heq.1) j hj
          · have hs := congrFun heq.2.2 j
            simpa [splice, hj] using hs
        exact Prod.ext hω (Prod.ext hh1 hh2)
      · intro q hq
        rcases q with ⟨p2, h1, h2s⟩
        rw [Finset.mem_product, Finset.mem_product] at hq
        obtain ⟨u2, _, hp2⟩ := Finset.mem_image.mp hq.1
        dsimp only at hp2
        simp only [Rwp, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        let h2 : Fin qH → ZMod r := fun j => if j < idx then u2 j else h2s j
        have hspl : splice idx h1 h2 = h2s := by
          funext j
          unfold splice h2
          by_cases hj : j < idx
          · simp only [hj, ↓reduceIte]
            exact ((prefixMask_eq_iff idx h1 h2s).mp (hq.2.1.1.trans hq.2.2.1.symm)) j hj
          · simp [hj]
        have hpm2 : prefixMask idx h2 = p2 := by
          rw [← hp2, prefixMask_eq_iff]
          intro j hj; simp [h2, hj]
        refine ⟨(ω, h1, h2), ?_, ?_⟩
        · simp only [F_all, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
          exact ⟨⟨hq.2.1.2, hspl ▸ hq.2.2.2⟩, hq.2.1.1⟩
        · exact Prod.ext hpm2 (Prod.ext rfl hspl)
    rw [hbij, Finset.card_product, Finset.card_product]
  have hF_eq_card : F_eq.card = r ^ idx.1 * ∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset, ∑ e : ZMod r, rowE wp e * rowE wp e := by
    rw [Finset.mul_sum, ← hPcard]
    have hfib : F_eq.card =
        ∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset,
          (F_eq.filter (fun t => (t.1, prefixMask idx t.2.1) = wp)).card :=
      Finset.card_eq_sum_card_fiberwise
        (f := fun t : Ω × (Fin qH → ZMod r) × (Fin qH → ZMod r) => (t.1, prefixMask idx t.2.1))
        (fun t _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨t.2.1, Finset.mem_univ _, rfl⟩⟩)
    rw [hfib]
    apply Finset.sum_congr rfl
    rintro ⟨ω, p⟩ _
    rw [Finset.mul_sum]
    have hfibE : (F_eq.filter (fun t => (t.1, prefixMask idx t.2.1) = (ω, p))).card =
        ∑ e : ZMod r, ((F_eq.filter (fun t => (t.1, prefixMask idx t.2.1) = (ω, p))).filter (fun t => t.2.1 idx = e)).card :=
      Finset.card_eq_sum_card_fiberwise
        (f := fun t : Ω × (Fin qH → ZMod r) × (Fin qH → ZMod r) => t.2.1 idx)
        (fun _ _ => Finset.mem_univ _)
    rw [hfibE]
    apply Finset.sum_congr rfl
    intro e _
    let Rwpe := Finset.univ.filter (fun h : Fin qH → ZMod r =>
      prefixMask idx h = p ∧ h idx = e ∧ I ω h = some idx)
    have hbij :
        ((F_eq.filter (fun t => (t.1, prefixMask idx t.2.1) = (ω, p))).filter (fun t => t.2.1 idx = e)).card =
        (Pset ×ˢ (Rwpe ×ˢ Rwpe)).card := by
      refine Finset.card_bij
        (fun t _ => (prefixMask idx t.2.2, (t.2.1, splice idx t.2.1 t.2.2))) ?_ ?_ ?_
      · intro t ht
        simp only [F_eq, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at ht
        refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨t.2.2, Finset.mem_univ _, rfl⟩,
          Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · simp only [Rwpe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ht.1.2.2, ht.2, ht.1.2.1 ▸ ht.1.1.1⟩
        · simp only [Rwpe, Finset.mem_filter, Finset.mem_univ, true_and]
          have hspl_idx : splice idx t.2.1 t.2.2 idx = e := by
            simp [splice, ← ht.1.1.2.2, ht.2]
          exact ⟨(prefixMask_splice idx t.2.1 t.2.2).trans ht.1.2.2, hspl_idx, ht.1.2.1 ▸ ht.1.1.2.1⟩
      · intro a ha b hb heq
        simp only [Finset.mem_filter, Prod.mk.injEq] at ha hb heq
        have hω : a.1 = b.1 := ha.1.2.1.trans hb.1.2.1.symm
        have hh1 : a.2.1 = b.2.1 := heq.2.1
        have hh2 : a.2.2 = b.2.2 := by
          funext j
          by_cases hj : j < idx
          · exact ((prefixMask_eq_iff idx a.2.2 b.2.2).mp heq.1) j hj
          · have hs := congrFun heq.2.2 j
            simpa [splice, hj] using hs
        exact Prod.ext hω (Prod.ext hh1 hh2)
      · intro q hq
        rcases q with ⟨p2, h1, h2s⟩
        rw [Finset.mem_product, Finset.mem_product] at hq
        obtain ⟨u2, _, hp2⟩ := Finset.mem_image.mp hq.1
        dsimp only at hp2
        simp only [Rwpe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        let h2 : Fin qH → ZMod r := fun j => if j < idx then u2 j else h2s j
        have hspl : splice idx h1 h2 = h2s := by
          funext j
          unfold splice h2
          by_cases hj : j < idx
          · simp only [hj, ↓reduceIte]
            exact ((prefixMask_eq_iff idx h1 h2s).mp (hq.2.1.1.trans hq.2.2.1.symm)) j hj
          · simp [hj]
        have hpm2 : prefixMask idx h2 = p2 := by
          rw [← hp2, prefixMask_eq_iff]
          intro j hj; simp [h2, hj]
        have hidx_eq : h1 idx = h2 idx := by
          have : h2 idx = h2s idx := by simp [h2]
          rw [this, hq.2.1.2.1, hq.2.2.2.1]
        refine ⟨(ω, h1, h2), ?_, ?_⟩
        · simp only [F_eq, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
          exact ⟨⟨⟨hq.2.1.2.2, hspl ▸ hq.2.2.2.2, hidx_eq⟩, hq.2.1.1⟩, hq.2.1.2.1⟩
        · exact Prod.ext hpm2 (Prod.ext rfl hspl)
    rw [hbij, Finset.card_product, Finset.card_product]
  -- 4. Upper-bound F_eq.card ≤ r^(qH - 1) * S_i.card!
  have hF_eq_le : F_eq.card ≤ r ^ (qH - 1) * S_i.card := by
    rw [hF_eq_card, ← hsum_row]
    have hinner :
        (∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset, ∑ e : ZMod r, rowE wp e * rowE wp e) ≤
        r ^ (qH - 1 - idx.1) * ∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset, row wp := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro wp _
      rw [← hsum_rowE wp, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      exact Nat.mul_le_mul_right _ (hrowE_le wp e)
    calc
      r ^ idx.1 * ∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset, ∑ e : ZMod r, rowE wp e * rowE wp e
        ≤ r ^ idx.1 * (r ^ (qH - 1 - idx.1) * ∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset, row wp) :=
          Nat.mul_le_mul_left _ hinner
      _ = (r ^ idx.1 * r ^ (qH - 1 - idx.1)) * ∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset, row wp := by ring
      _ = r ^ (qH - 1) * ∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset, row wp := by
          rw [← pow_add]
          have hidx_lt : idx.1 < qH := idx.2
          have hadd : idx.1 + (qH - 1 - idx.1) = qH - 1 := by omega
          rw [hadd]
  -- 5. Lower-bound F_all.card via Cauchy-Schwarz on Ω × Pset!
  have hcs := cauchy_schwarz_sum_sq_rat ((Finset.univ : Finset Ω) ×ˢ Pset) (fun wp => (row wp : ℚ))
  have hcard_prod : (((Finset.univ : Finset Ω) ×ˢ Pset).card : ℚ) =
      (Fintype.card Ω : ℚ) * (r : ℚ) ^ idx.1 := by
    rw [Finset.card_product, Finset.card_univ, hPcard]; push_cast; rfl
  rw [hcard_prod] at hcs
  have hsum_q : (∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset, (row wp : ℚ)) = (S_i.card : ℚ) := by
    exact_mod_cast hsum_row
  rw [hsum_q] at hcs
  have hF_all_q : (F_all.card : ℚ) =
      (r : ℚ) ^ idx.1 * ∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset, (row wp : ℚ) ^ 2 := by
    have := congrArg (fun m : ℕ => (m : ℚ)) hF_all_card
    push_cast at this
    simpa [sq] using this
  have hF_all_ge : (S_i.card : ℚ) ^ 2 / (Fintype.card Ω : ℚ) ≤ (F_all.card : ℚ) := by
    rw [div_le_iff₀ hΩpos, hF_all_q]
    calc
      (S_i.card : ℚ) ^ 2
        ≤ ((Fintype.card Ω : ℚ) * (r : ℚ) ^ idx.1) *
            ∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset, (row wp : ℚ) ^ 2 := hcs
      _ = (r : ℚ) ^ idx.1 * (∑ wp ∈ (Finset.univ : Finset Ω) ×ˢ Pset, (row wp : ℚ) ^ 2) *
            (Fintype.card Ω : ℚ) := by ring
  have hF_eq_q : (F_eq.card : ℚ) ≤ (r : ℚ) ^ (qH - 1) * (S_i.card : ℚ) := by
    exact_mod_cast hF_eq_le
  have hF_ne_q : (F_ne.card : ℚ) = (F_all.card : ℚ) - (F_eq.card : ℚ) := by
    have := congrArg (fun m : ℕ => (m : ℚ)) hFpart
    push_cast at this; linarith
  have hden_pos : (0 : ℚ) < (Fintype.card Ω : ℚ) * (r : ℚ) ^ (2 * qH) :=
    mul_pos hΩpos (pow_pos hrpos (2 * qH))
  have hΩ0 : (Fintype.card Ω : ℚ) ≠ 0 := ne_of_gt hΩpos
  have hr0 : (r : ℚ) ≠ 0 := ne_of_gt hrpos
  have hqH_pos : 1 ≤ qH := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h0; exact Fin.elim0 (h0 ▸ idx)))
  have hpow_split : (r : ℚ) ^ (qH - 1) * (r : ℚ) = (r : ℚ) ^ qH := by
    rw [← pow_succ, Nat.sub_add_cancel hqH_pos]
  have hpow_div : (r : ℚ) ^ qH / (r : ℚ) = (r : ℚ) ^ (qH - 1) := by
    rw [← hpow_split, mul_div_cancel_right₀ _ hr0]
  have hident :
      (acc_i ^ 2 - acc_i / (r : ℚ)) * ((Fintype.card Ω : ℚ) * (r : ℚ) ^ (2 * qH)) =
      (S_i.card : ℚ) ^ 2 / (Fintype.card Ω : ℚ) - (r : ℚ) ^ (qH - 1) * (S_i.card : ℚ) := by
    unfold acc_i N
    have h2q : (r : ℚ) ^ (2 * qH) = ((r : ℚ) ^ qH) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [h2q, ← hpow_div]
    have hrq0 : (r : ℚ) ^ qH ≠ 0 := pow_ne_zero qH hr0
    field_simp [hΩ0, hr0, hrq0]
    dsimp only [S_i]
    ring
  have hfrk_mul : frk_i * ((Fintype.card Ω : ℚ) * (r : ℚ) ^ (2 * qH)) = (F_ne.card : ℚ) := by
    unfold frk_i
    exact div_mul_cancel₀ _ (ne_of_gt hden_pos)
  apply le_of_mul_le_mul_right _ hden_pos
  rw [hident, hfrk_mul, hF_ne_q]
  linarith

/-- **Full `q_H`-Query Bellare-Neven (2006) Finite Forking Lemma**:
    For ANY `q_H ≥ 1`, ANY nonempty `[Fintype Ω]`, prime `r`, and acceptance-index map
    `I : Ω → (Fin qH → ZMod r) → Option (Fin qH)`, let `acc` be the probability that `I ω h ≠ none`,
    and `frk` be the exact probability of the `q_H`-query Bellare-Neven forking experiment
    (running `I ω h1 = some idx`, rewinding with `splice idx h1 h2`, and checking
    `I ω (splice idx h1 h2) = some idx ∧ h1 idx ≠ h2 idx`). Then:
      **`acc * (acc / q_H - 1 / r) ≤ frk`** in `ℚ`! -/
theorem bellare_neven_forking_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {r qH : ℕ} [Fact r.Prime] (hqH : 0 < qH)
    (I : Ω → (Fin qH → ZMod r) → Option (Fin qH)) :
    let N : ℚ := (Fintype.card Ω : ℚ) * (r : ℚ) ^ qH
    let acc : ℚ :=
      ((Finset.univ.filter (fun u : Ω × (Fin qH → ZMod r) => (I u.1 u.2).isSome)).card : ℚ) / N
    let frk : ℚ :=
      ((Finset.univ.filter (fun t : Ω × (Fin qH → ZMod r) × (Fin qH → ZMod r) =>
        ∃ idx : Fin qH,
          I t.1 t.2.1 = some idx ∧
          I t.1 (splice idx t.2.1 t.2.2) = some idx ∧
          t.2.1 idx ≠ t.2.2 idx)).card : ℚ) /
      ((Fintype.card Ω : ℚ) * (r : ℚ) ^ (2 * qH))
    acc * (acc / (qH : ℚ) - 1 / (r : ℚ)) ≤ frk := by
  intro N acc frk
  have hΩpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hqHpos : (0 : ℚ) < (qH : ℚ) := Nat.cast_pos.mpr hqH
  let acc_i : Fin qH → ℚ := fun idx =>
    ((Finset.univ.filter (fun u : Ω × (Fin qH → ZMod r) => I u.1 u.2 = some idx)).card : ℚ) / N
  let frk_i : Fin qH → ℚ := fun idx =>
    ((Finset.univ.filter (fun t : Ω × (Fin qH → ZMod r) × (Fin qH → ZMod r) =>
      I t.1 t.2.1 = some idx ∧
      I t.1 (splice idx t.2.1 t.2.2) = some idx ∧
      t.2.1 idx ≠ t.2.2 idx)).card : ℚ) /
    ((Fintype.card Ω : ℚ) * (r : ℚ) ^ (2 * qH))
  -- Disjoint decomposition across `idx : Fin qH`
  have hsum_acc : (∑ idx : Fin qH, acc_i idx) = acc := by
    unfold acc_i acc
    rw [← Finset.sum_div]
    congr 1
    have hnat :
        (∑ idx : Fin qH, (Finset.univ.filter (fun u : Ω × (Fin qH → ZMod r) => I u.1 u.2 = some idx)).card) =
        (Finset.univ.filter (fun u : Ω × (Fin qH → ZMod r) => (I u.1 u.2).isSome)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, Option.isSome_iff_exists]
      · intro i _ j _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_filter] at hu1 hu2
        exact hne (Option.some.inj (hu1.2.symm.trans hu2.2))
    exact_mod_cast hnat
  have hsum_frk : (∑ idx : Fin qH, frk_i idx) = frk := by
    unfold frk_i frk
    rw [← Finset.sum_div]
    congr 1
    have hnat :
        (∑ idx : Fin qH, (Finset.univ.filter (fun t : Ω × (Fin qH → ZMod r) × (Fin qH → ZMod r) =>
          I t.1 t.2.1 = some idx ∧ I t.1 (splice idx t.2.1 t.2.2) = some idx ∧ t.2.1 idx ≠ t.2.2 idx)).card) =
        (Finset.univ.filter (fun t : Ω × (Fin qH → ZMod r) × (Fin qH → ZMod r) =>
          ∃ idx : Fin qH, I t.1 t.2.1 = some idx ∧ I t.1 (splice idx t.2.1 t.2.2) = some idx ∧ t.2.1 idx ≠ t.2.2 idx)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext t
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      · intro i _ j _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_filter] at ht1 ht2
        exact hne (Option.some.inj (ht1.2.1.symm.trans ht2.2.1))
    exact_mod_cast hnat
  have hper : ∑ idx : Fin qH, (acc_i idx ^ 2 - acc_i idx / (r : ℚ)) ≤ frk := by
    rw [← hsum_frk]
    exact Finset.sum_le_sum (fun idx _ => bellare_neven_per_index_bound I idx)
  have hcs := cauchy_schwarz_sum_sq_rat (Finset.univ : Finset (Fin qH)) acc_i
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  rw [hsum_acc] at hcs
  have hsq : acc ^ 2 / (qH : ℚ) ≤ ∑ idx : Fin qH, acc_i idx ^ 2 :=
    (div_le_iff₀ hqHpos).mpr (by linarith)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_acc] at hper
  have hring : acc * (acc / (qH : ℚ) - 1 / (r : ℚ)) = acc ^ 2 / (qH : ℚ) - acc / (r : ℚ) := by ring
  linarith

/-- Causal prefix-consistency of a `q_H`-query ROM prover `A`:
    if two oracle tables agree strictly before query `idx` and both output query index `idx`,
    the prover submitted the EXACT SAME first-round commitment `a1 = a2` at query `idx`! -/
def PrefixConsistent {Ω Com Resp : Type*} {r qH : ℕ}
    (A : Ω → (Fin qH → ZMod r) → Option (Fin qH × Com × Resp)) : Prop :=
  ∀ ω h1 h2 idx a1 s1 a2 s2,
    (∀ j : Fin qH, j < idx → h1 j = h2 j) →
    A ω h1 = some (idx, a1, s1) →
    A ω h2 = some (idx, a2, s2) →
    a1 = a2

/-- Acceptance-index extractor for a `q_H`-query ROM prover `A` on statement `x`:
    returns `some idx` iff `A ω h = some (idx, a, s)` and `sp.verify x a (h idx) s`. -/
noncomputable def fsAcceptIdx {Stmt Wit Com Resp Ω : Type*} {r qH : ℕ} [Fact r.Prime]
    (sp : SigmaProtocol Stmt Wit Com Resp r) (x : Stmt)
    (A : Ω → (Fin qH → ZMod r) → Option (Fin qH × Com × Resp))
    (ω : Ω) (h : Fin qH → ZMod r) : Option (Fin qH) := by
  classical
  exact match A ω h with
    | none => none
    | some (idx, a, s) => if sp.verify x a (h idx) s then some idx else none

/-- **Forking Extractor Yields a Valid Witness**:
    Any forking event of a prefix-consistent ROM prover `A` directly invokes `sp.specialSound`
    to extract a valid witness `w` with `sp.rel x w`! -/
theorem fs_extractor_yields_witness {Stmt Wit Com Resp Ω : Type*} {r qH : ℕ} [Fact r.Prime]
    (sp : SigmaProtocol Stmt Wit Com Resp r) (x : Stmt)
    (A : Ω → (Fin qH → ZMod r) → Option (Fin qH × Com × Resp))
    (hcons : PrefixConsistent A)
    (ω : Ω) (h1 h2 : Fin qH → ZMod r) (idx : Fin qH)
    (hacc1 : fsAcceptIdx sp x A ω h1 = some idx)
    (hacc2 : fsAcceptIdx sp x A ω (splice idx h1 h2) = some idx)
    (hne : h1 idx ≠ h2 idx) :
    ∃ w : Wit, sp.rel x w := by
  unfold fsAcceptIdx at hacc1 hacc2
  rcases hA1 : A ω h1 with _ | ⟨idx1, a1, s1⟩
  · simp [hA1] at hacc1
  · rcases hA2 : A ω (splice idx h1 h2) with _ | ⟨idx2, a2, s2⟩
    · simp [hA2] at hacc2
    · simp only [hA1] at hacc1
      simp only [hA2] at hacc2
      split_ifs at hacc1 with hv1
      split_ifs at hacc2 with hv2
      have hi1 : idx1 = idx := Option.some.inj hacc1
      have hi2 : idx2 = idx := Option.some.inj hacc2
      subst idx1; subst idx2
      have hpre : ∀ j : Fin qH, j < idx → h1 j = splice idx h1 h2 j := by
        intro j hj; simp [splice, hj]
      have ha : a1 = a2 := hcons ω h1 (splice idx h1 h2) idx a1 s1 a2 s2 hpre hA1 hA2
      subst ha
      have hspl : splice idx h1 h2 idx = h2 idx := by simp [splice]
      rw [hspl] at hv2
      exact sp.specialSound x a1 (h1 idx) (h2 idx) s1 s2 hne hv1 hv2

/-- **Fiat-Shamir Soundness Bound for False Statements (`acc ≤ q_H / r`)**:
    For ANY false statement (`¬ ∃ w, sp.rel x w`) and ANY prefix-consistent `q_H`-query ROM
    prover `A` (`q_H ≥ 1`), NO forking pair can exist (`frk = 0`), forcing **`acc ≤ q_H / r`** in `ℚ`! -/
theorem fs_false_statement_soundness_bound {Stmt Wit Com Resp Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] {r qH : ℕ} [Fact r.Prime] (hqH : 0 < qH)
    (sp : SigmaProtocol Stmt Wit Com Resp r) (x : Stmt)
    (hfalse : ¬ ∃ w : Wit, sp.rel x w)
    (A : Ω → (Fin qH → ZMod r) → Option (Fin qH × Com × Resp))
    (hcons : PrefixConsistent A) :
    let N : ℚ := (Fintype.card Ω : ℚ) * (r : ℚ) ^ qH
    let acc : ℚ :=
      ((Finset.univ.filter (fun u : Ω × (Fin qH → ZMod r) =>
        (fsAcceptIdx sp x A u.1 u.2).isSome)).card : ℚ) / N
    acc ≤ (qH : ℚ) / (r : ℚ) := by
  intro N acc
  have hbn := bellare_neven_forking_bound hqH (fsAcceptIdx sp x A)
  have hfrk_empty :
      (Finset.univ.filter (fun t : Ω × (Fin qH → ZMod r) × (Fin qH → ZMod r) =>
        ∃ idx : Fin qH,
          fsAcceptIdx sp x A t.1 t.2.1 = some idx ∧
          fsAcceptIdx sp x A t.1 (splice idx t.2.1 t.2.2) = some idx ∧
          t.2.1 idx ≠ t.2.2 idx)) = ∅ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨idx, h1, h2, hne⟩
    exact hfalse (fs_extractor_yields_witness sp x A hcons t.1 t.2.1 t.2.2 idx h1 h2 hne)
  dsimp only at hbn
  rw [hfrk_empty, Finset.card_empty, Nat.cast_zero, zero_div] at hbn
  have hΩpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hqHpos : (0 : ℚ) < (qH : ℚ) := Nat.cast_pos.mpr hqH
  have hacc_nn : 0 ≤ acc := div_nonneg (Nat.cast_nonneg _) (mul_pos hΩpos (pow_pos hrpos qH)).le
  by_cases h0 : acc = 0
  · rw [h0]; exact div_nonneg hqHpos.le hrpos.le
  · have hpos : 0 < acc := lt_of_le_of_ne hacc_nn (Ne.symm h0)
    have hfac : acc / (qH : ℚ) - 1 / (r : ℚ) ≤ 0 := by nlinarith
    have h1 : acc / (qH : ℚ) ≤ 1 / (r : ℚ) := by linarith
    have h2 : acc ≤ (1 / (r : ℚ)) * (qH : ℚ) := (div_le_iff₀ hqHpos).mp h1
    calc
      acc ≤ (1 / (r : ℚ)) * (qH : ℚ) := h2
      _ = (qH : ℚ) / (r : ℚ) := by ring

end ForkingLemmas

-- ============================================================================
-- Section 4: Programmable Lazy-Sampling ROM Zero-Knowledge & Abort Bound
-- ============================================================================

section ROMZeroKnowledge

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {r : ℕ} [Fact r.Prime]

/-- Real Fiat-Shamir ROM experiment for Schnorr (with secret `x`, nonce `k`, and random oracle `H`):
    outputs the joint view `((R = [k]P, e = H(R), s = k + H(R) * x), H)`. -/
def fsSchnorrRealROM (P : G) (x : ZMod r) (kH : ZMod r × (G → ZMod r)) :
    (G × ZMod r × ZMod r) × (G → ZMod r) :=
  let R := scalarMul P kH.1
  let e := kH.2 R
  ((R, e, kH.1 + e * x), kH.2)

/-- Programmable lazy-sampling ROM simulator for Schnorr (WITHOUT knowing `x`!):
    given `(s, e)` and a base oracle `H`, computes `R = [s]P - [e]Q`, programs
    `H' = Function.update H R e`, and outputs `((R, e, s), H')`. -/
def fsSchnorrSimROM (P Q : G) (seH : ZMod r × ZMod r × (G → ZMod r)) :
    (G × ZMod r × ZMod r) × (G → ZMod r) :=
  let R := scalarMul P seH.1 - scalarMul Q seH.2.1
  ((R, seH.2.1, seH.1), Function.update seH.2.2 R seH.2.1)

/-- Exact bijection on `(k, e_overwritten, H_real) ≃ (s, e, H_base)` linking the real FS-ROM
    prover (with dummy coin `v : ZMod r`) and the lazy-sampling programmable ROM simulator
    `(s, e, H_base)`!
    - Forward: `(k, v, H) ↦ (s = k + H([k]P)*x, e = H([k]P), H_base = Function.update H ([k]P) v)`
    - Inverse: `(s, e, H_base) ↦ (k = s - e*x, v = H_base([s]P - [e]Q), H = Function.update H_base ([s]P - [e]Q) e)`! -/
def fsRomProgrammableEquiv (P : G) (hordP : r • P = 0) (x : ZMod r) :
    (ZMod r × ZMod r × (G → ZMod r)) ≃ (ZMod r × ZMod r × (G → ZMod r)) where
  toFun kvH :=
    let R := scalarMul P kvH.1
    let e := kvH.2.2 R
    (kvH.1 + e * x, e, Function.update kvH.2.2 R kvH.2.1)
  invFun seH :=
    let R := scalarMul P seH.1 - scalarMul (scalarMul P x) seH.2.1
    (seH.1 - seH.2.1 * x, seH.2.2 R, Function.update seH.2.2 R seH.2.1)
  left_inv kvH := by
    rcases kvH with ⟨k, v, H⟩
    dsimp only
    have hR : scalarMul P (k + H (scalarMul P k) * x) -
        scalarMul (scalarMul P x) (H (scalarMul P k)) = scalarMul P k := by
      rw [scalarMul_add hordP, scalarMul_mul hordP]; abel
    rw [hR]
    refine Prod.ext (by ring) (Prod.ext ?_ ?_)
    · simp [Function.update_self]
    · funext g
      by_cases hg : g = scalarMul P k
      · subst hg; simp [Function.update_self]
      · simp [Function.update_of_ne hg]
  right_inv seH := by
    rcases seH with ⟨s, e, Hb⟩
    dsimp only
    have hR : scalarMul P (s - e * x) = scalarMul P s - scalarMul (scalarMul P x) e := by
      rw [scalarMul_sub hordP, scalarMul_mul hordP]
    rw [hR]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Function.update_self]
    · simp [Function.update_self]
    · funext g
      by_cases hg : g = scalarMul P s - scalarMul (scalarMul P x) e
      · subst hg; simp [Function.update_self]
      · simp [Function.update_of_ne hg]

/-- **Exact Joint Transcript + Programmed-Oracle Zero-Knowledge Identity (Zero TVD)**:
    For EVERY joint view `view = ((R, e, s), H_out)` (containing BOTH the Fiat-Shamir proof AND
    the ENTIRE random oracle table `H_out : G → ZMod r`), the real FS-ROM distribution and the
    lazy-sampling programmable simulator distribution assign IDENTICAL probabilities (zero TVD)! -/
theorem fs_rom_zk_joint_dist_eq (P : G) (hordP : r • P = 0) (x : ZMod r)
    (view : (G × ZMod r × ZMod r) × (G → ZMod r)) :
    (Finset.univ.filter (fun kvH : ZMod r × ZMod r × (G → ZMod r) =>
      fsSchnorrRealROM P x (kvH.1, kvH.2.2) = view)).card =
    (Finset.univ.filter (fun seH : ZMod r × ZMod r × (G → ZMod r) =>
      fsSchnorrSimROM P (scalarMul P x) seH = view)).card := by
  let eqv := fsRomProgrammableEquiv P hordP x
  have hpt : ∀ kvH : ZMod r × ZMod r × (G → ZMod r),
      fsSchnorrRealROM P x (kvH.1, kvH.2.2) =
      fsSchnorrSimROM P (scalarMul P x) (eqv kvH) := by
    intro ⟨k, v, H⟩
    change fsSchnorrRealROM P x (k, H) =
      fsSchnorrSimROM P (scalarMul P x)
        (k + H (scalarMul P k) * x, H (scalarMul P k), Function.update H (scalarMul P k) v)
    unfold fsSchnorrRealROM fsSchnorrSimROM
    dsimp only
    have hR : scalarMul P (k + H (scalarMul P k) * x) -
        scalarMul (scalarMul P x) (H (scalarMul P k)) = scalarMul P k := by
      rw [scalarMul_add hordP, scalarMul_mul hordP]; abel
    rw [hR]
    refine Prod.ext rfl ?_
    funext g
    by_cases hg : g = scalarMul P k
    · subst hg; simp [Function.update_self]
    · simp [Function.update_of_ne hg]
  refine Finset.card_bij (fun kvH _ => eqv kvH) ?_ ?_ ?_
  · intro kvH hkvH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkvH ⊢
    rw [← hpt kvH]; exact hkvH
  · intro a _ b _ h; exact eqv.injective h
  · intro seH hseH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hseH
    refine ⟨eqv.symm seH, ?_, eqv.apply_symm_apply seH⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpt (eqv.symm seH), eqv.apply_symm_apply seH]
    exact hseH

omit [Fintype G] in
/-- **Lazy-Programming Prior-Query Collision / Abort Bound (`<= q_D / r`)**:
    If a distinguisher has already fixed a set `Q_prior : Finset G` of `|Q_prior| ≤ q_D` prior
    random-oracle queries before invoking the programmable simulator, then over uniform
    `(s, e) ∈ (ZMod r)^2` the probability that the simulated commitment `R = [s]P - [e]Q`
    collides with `Q_prior` (causing a programming abort) is AT MOST `q_D / r` in `ℚ`! -/
theorem fs_rom_programming_abort_bound (P Q : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (Q_prior : Finset G) (qD : ℕ) (hqD : Q_prior.card ≤ qD) :
    ((Finset.univ.filter (fun se : ZMod r × ZMod r =>
      scalarMul P se.1 - scalarMul Q se.2 ∈ Q_prior)).card : ℚ) / ((r : ℚ) ^ 2) ≤
      (qD : ℚ) / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hsub : Finset.univ.filter (fun se : ZMod r × ZMod r =>
      scalarMul P se.1 - scalarMul Q se.2 ∈ Q_prior) ⊆
      Q_prior.biUnion (fun a => Finset.univ.filter (fun se : ZMod r × ZMod r =>
        scalarMul P se.1 - scalarMul Q se.2 = a)) := by
    intro se hse
    have hmem := (Finset.mem_filter.mp hse).2
    exact Finset.mem_biUnion.mpr ⟨_, hmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hper_a : ∀ a : G,
      (Finset.univ.filter (fun se : ZMod r × ZMod r =>
        scalarMul P se.1 - scalarMul Q se.2 = a)).card ≤ r := by
    intro a
    have hinj : Set.InjOn Prod.snd
        ((Finset.univ.filter (fun se : ZMod r × ZMod r =>
          scalarMul P se.1 - scalarMul Q se.2 = a) : Finset (ZMod r × ZMod r)) : Set (ZMod r × ZMod r)) := by
      intro x hx y hy he
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have hs : scalarMul P x.1 = scalarMul P y.1 := by
        rw [he] at hx'
        have := hx'.trans hy'.symm
        exact sub_left_inj.mp this
      exact Prod.ext (scalarMul_injective hordP hP hs) he
    have hle := Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) hinj
    simpa [ZMod.card] using hle
  have hcard_nat :
      (Finset.univ.filter (fun se : ZMod r × ZMod r =>
        scalarMul P se.1 - scalarMul Q se.2 ∈ Q_prior)).card ≤ qD * r := by
    calc
      (Finset.univ.filter (fun se : ZMod r × ZMod r =>
          scalarMul P se.1 - scalarMul Q se.2 ∈ Q_prior)).card
        ≤ (Q_prior.biUnion (fun a => Finset.univ.filter (fun se : ZMod r × ZMod r =>
            scalarMul P se.1 - scalarMul Q se.2 = a))).card := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ Q_prior, (Finset.univ.filter (fun se : ZMod r × ZMod r =>
            scalarMul P se.1 - scalarMul Q se.2 = a)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ Q_prior, r := Finset.sum_le_sum (fun a _ => hper_a a)
      _ = Q_prior.card * r := by simp
      _ ≤ qD * r := Nat.mul_le_mul_right r hqD
  have hcard_q : ((Finset.univ.filter (fun se : ZMod r × ZMod r =>
      scalarMul P se.1 - scalarMul Q se.2 ∈ Q_prior)).card : ℚ) ≤ (qD : ℚ) * (r : ℚ) := by
    exact_mod_cast hcard_nat
  have h1 : ((Finset.univ.filter (fun se : ZMod r × ZMod r =>
      scalarMul P se.1 - scalarMul Q se.2 ∈ Q_prior)).card : ℚ) / ((r : ℚ) ^ 2) ≤
      ((qD : ℚ) * (r : ℚ)) / ((r : ℚ) ^ 2) :=
    div_le_div_of_nonneg_right hcard_q (pow_pos hrpos 2).le
  have hr0 : (r : ℚ) ≠ 0 := ne_of_gt hrpos
  have h2 : ((qD : ℚ) * (r : ℚ)) / ((r : ℚ) ^ 2) = (qD : ℚ) / (r : ℚ) := by
    field_simp [hr0]
  linarith

end ROMZeroKnowledge

end FiatShamirSigmaROM
