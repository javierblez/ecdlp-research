import Mathlib

/-!
# T-2515 (R54.3): Cheon Two-Stage Multiplicative-Coset Auxiliary-Input Recovery in Lean 4

Standalone Lean 4 + Mathlib formalization over any prime-order elliptic-curve group
`[AddCommGroup G]` with generator `P : G` satisfying `r • P = 0`, `P ≠ 0` (prime `r`),
and primitive root `g : ZMod r` (`g ≠ 0`, `orderOf g = r - 1`) with divisor `d * q1 = r - 1`:

1. **Prime-Order Group Core**: `ZMod r` scalar multiplication `ecMul`, algebraic laws,
   trivial kernel (`ecMul_eq_zero_iff`), and injectivity (`ecMul_injective`).
2. **Stage-1 Multiplicative-Coset Recovery**:
   - `cheon_coset_power_invariance`: `(g ^ (k0 + k1 * q1)) ^ d = g ^ (d * k0)` in `ZMod r`,
   - `cheon_stage1_bsgs_collision`: Stage-1 BSGS collision `[g^(d*j)]P = [(g^(d*m1))⁻¹ ^ i]Q_d`
     implies `n^d = g^(d*(i*m1 + j))` and `[g^(d*(i*m1 + j))]P = Q_d`,
   - `cheon_stage1_coset_recovery`: when `orderOf g = r - 1`, `n^d = g^(d*k0)` forces exact
     coset membership `∃ k1 < d, n = g^(k0 % q1 + k1 * q1)`,
   - `cheon_stage1_completeness`: every valid `k0 = i * m1 + j` triggers the Stage-1 collision.
3. **Stage-2 Recovery, Full Two-Stage Soundness & `G_6` Kernel**:
   - `cheon_zeta_pow_d`: `(g ^ q1) ^ d = 1`,
   - `cheon_stage2_bsgs_collision`: Stage-2 BSGS collision `[ζ^b]([g^k0]P) = [(ζ^m2)⁻¹ ^ a]Q`
     recovers exact `n_rec = g^(k0 + (a*m2 + b)*q1) = n`, `[n_rec]P = Q`, and `[n_rec^d]P = Q_d`,
   - `cheon_stage2_completeness`: every valid `k1 = a * m2 + b` triggers the Stage-2 collision,
   - `cheon_two_stage_full_recovery`: end-to-end Stage-1 + Stage-2 soundness recovering `n` and
     both certificates `[n]P = Q` and `[n^d]P = Q_d`,
   - `cheon_g6_d6_kernel`: for `d = 6` and any `G_6` unit `u` (`u^6 = 1`), `(u * n)^6 = n^6`,
   - `cheon_bsgs_grid_coverage`: `m1 = Nat.sqrt q1 + 1`, `m2 = Nat.sqrt d + 1` cover all
     `k0 < q1` and `k1 < d` with total worst-case grid size `2 * (Nat.sqrt q1 + Nat.sqrt d) + 4`.

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace CheonAuxInputRecovery

-- ============================================================================
-- Section 1: Prime-Order Elliptic-Curve Group Core
-- ============================================================================

section GroupCore

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication `[a]Q := a.val • Q` by `a : ZMod r`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  simp [ecMul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  simp [ecMul, ZMod.val_one]

omit [Fact r.Prime] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  have hdiv := Nat.div_add_mod m r
  calc (m % r) • Q = (r * (m / r)) • Q + (m % r) • Q := by
        rw [mul_nsmul, hord, nsmul_zero, zero_add]
    _ = (r * (m / r) + m % r) • Q := (add_nsmul _ _ _).symm
    _ = m • Q := by rw [hdiv]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  simp only [ecMul, ZMod.val_add]
  rw [nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  simp only [ecMul, ZMod.val_mul]
  rw [nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -ecMul a Q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord, ecMul_neg Q hord, ← sub_eq_add_neg]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      simp [ecMul]
    rw [ecMul_one] at h1
    exact hP h1
  · intro ha
    rw [ha, ecMul_zero]

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

end GroupCore

-- ============================================================================
-- Section 2: Stage-1 Multiplicative-Coset Recovery (Cheon 2006)
-- ============================================================================

section CheonStage1

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- **Coset Power Invariance**:
    When `d * q1 = r - 1` and `g ≠ 0` in `ZMod r`, raising `g ^ (k0 + k1 * q1)` to the `d`-th
    power eliminates the `k1 * q1` coset shift: `(g ^ (k0 + k1 * q1)) ^ d = g ^ (d * k0)`. -/
theorem cheon_coset_power_invariance (g : ZMod r) (hg : g ≠ 0)
    (d q1 k0 k1 : ℕ) (hdq : d * q1 = r - 1) :
    (g ^ (k0 + k1 * q1)) ^ d = g ^ (d * k0) := by
  have hflt : g ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hg
  rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm k0 d]
  have hexp : k1 * q1 * d = (r - 1) * k1 := by rw [← hdq]; ring
  rw [hexp, pow_mul g (r - 1) k1, hflt, one_pow, mul_one]

/-- **Stage-1 BSGS Collision Soundness**:
    If `[g^(d*j)]P = [(g^(d*m1))⁻¹ ^ i]([n^d]P)`, then `n^d = g^(d*(i*m1 + j))` and
    `[g^(d*(i*m1 + j))]P = [n^d]P`. -/
theorem cheon_stage1_bsgs_collision (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (g n : ZMod r) (hg : g ≠ 0) (d m1 i j : ℕ)
    (hcoll : ecMul (g ^ (d * j)) P = ecMul (((g ^ (d * m1))⁻¹) ^ i) (ecMul (n ^ d) P)) :
    n ^ d = g ^ (d * (i * m1 + j)) ∧ ecMul (g ^ (d * (i * m1 + j))) P = ecMul (n ^ d) P := by
  rw [← ecMul_mul P hordP] at hcoll
  have hsc := ecMul_injective P hordP hP hcoll
  have hpow_ne : (g ^ (d * m1)) ^ i ≠ 0 := pow_ne_zero i (pow_ne_zero (d * m1) hg)
  have hinv : ((g ^ (d * m1))⁻¹) ^ i * (g ^ (d * m1)) ^ i = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero (d * m1) hg), one_pow]
  have hnd : n ^ d = g ^ (d * (i * m1 + j)) := by
    calc n ^ d = (((g ^ (d * m1))⁻¹) ^ i * n ^ d) * (g ^ (d * m1)) ^ i := by
          rw [mul_comm (((g ^ (d * m1))⁻¹) ^ i), mul_assoc, hinv, mul_one]
      _ = g ^ (d * j) * (g ^ (d * m1)) ^ i := by rw [← hsc]
      _ = g ^ (d * j) * g ^ (d * m1 * i) := by rw [← pow_mul]
      _ = g ^ (d * j + d * m1 * i) := (pow_add g _ _).symm
      _ = g ^ (d * (i * m1 + j)) := by congr 1; ring
  exact ⟨hnd, by rw [← hnd]⟩

/-- **Stage-1 Exact Multiplicative Coset Recovery**:
    When `g` is a primitive root modulo `r` (`orderOf g = r - 1`), `d * q1 = r - 1` (`d > 0`, `q1 > 0`),
    and `n = g ^ k` satisfies `n ^ d = g ^ (d * k0)`, then `k ≡ k0 (mod q1)` and there exists a unique
    coset index `k1 < d` such that `n = g ^ (k0 % q1 + k1 * q1)`! -/
theorem cheon_stage1_coset_recovery (g n : ZMod r) (hg : g ≠ 0)
    (hprim : orderOf g = r - 1) (d q1 k k0 : ℕ) (hd : 0 < d) (hq1 : 0 < q1)
    (hdq : d * q1 = r - 1) (hn : n = g ^ k) (hnd : n ^ d = g ^ (d * k0)) :
    k % q1 = k0 % q1 ∧ ∃ k1 : ℕ, k1 < d ∧ n = g ^ (k0 % q1 + k1 * q1) := by
  have hflt : g ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hg
  have hpow_eq : g ^ (d * k) = g ^ (d * k0) := by
    rw [mul_comm d k, pow_mul, ← hn, hnd]
  have hmod_r1 : (d * k) % (r - 1) = (d * k0) % (r - 1) := by
    let u : (ZMod r)ˣ := Units.mk0 g hg
    have hu_ord : orderOf u = r - 1 := by
      rw [← orderOf_units]
      simpa [u] using hprim
    have hu_pow : u ^ (d * k) = u ^ (d * k0) := by
      apply Units.ext
      simpa [u] using hpow_eq
    rw [← hu_ord]
    exact pow_eq_pow_iff_modEq.mp hu_pow
  have hmod_q1 : k % q1 = k0 % q1 := by
    rw [← hdq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod_r1
    exact Nat.eq_of_mul_eq_mul_left hd hmod_r1
  refine ⟨hmod_q1, ?_⟩
  let k_red := k % (r - 1)
  have hk_lt : k_red < d * q1 := by
    rw [hdq]
    have hr1 : 0 < r - 1 := by rw [← hdq]; exact Nat.mul_pos hd hq1
    exact Nat.mod_lt k hr1
  have hk_mod_q1 : k_red % q1 = k0 % q1 := by
    have hq_dvd : q1 ∣ (r - 1) := ⟨d, by rw [← hdq, mul_comm]⟩
    rw [Nat.mod_mod_of_dvd k hq_dvd, hmod_q1]
  refine ⟨k_red / q1, Nat.div_lt_of_lt_mul (by rwa [mul_comm]), ?_⟩
  have hdecomp : k0 % q1 + (k_red / q1) * q1 = k_red := by
    rw [← hk_mod_q1, mul_comm, add_comm]
    exact Nat.div_add_mod k_red q1
  rw [hdecomp, hn]
  have hdiv := Nat.div_add_mod k (r - 1)
  calc g ^ k = g ^ ((r - 1) * (k / (r - 1)) + k_red) := by rw [hdiv]
    _ = (g ^ (r - 1)) ^ (k / (r - 1)) * g ^ k_red := by rw [pow_add, pow_mul]
    _ = g ^ k_red := by rw [hflt, one_pow, one_mul]

/-- **Stage-1 Completeness**:
    Whenever `n = g ^ (k0 + k1 * q1)` with `k0 = i * m1 + j`, the Stage-1 baby step `[g^(d*j)]P`
    and giant step `[(g^(d*m1))⁻¹ ^ i]([n^d]P)` ALWAYS collide! -/
theorem cheon_stage1_completeness (P : G) (hordP : r • P = 0)
    (g : ZMod r) (hg : g ≠ 0) (d q1 m1 i j k1 : ℕ) (hdq : d * q1 = r - 1) :
    let n := g ^ ((i * m1 + j) + k1 * q1)
    ecMul (g ^ (d * j)) P = ecMul (((g ^ (d * m1))⁻¹) ^ i) (ecMul (n ^ d) P) := by
  dsimp only
  rw [cheon_coset_power_invariance g hg d q1 (i * m1 + j) k1 hdq, ← ecMul_mul P hordP]
  congr 1
  have hinv : ((g ^ (d * m1))⁻¹) ^ i * (g ^ (d * m1)) ^ i = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero (d * m1) hg), one_pow]
  have hsplit : g ^ (d * (i * m1 + j)) = (g ^ (d * m1)) ^ i * g ^ (d * j) := by
    rw [← pow_mul, ← pow_add]
    congr 1; ring
  rw [hsplit, ← mul_assoc, hinv, one_mul]

end CheonStage1

-- ============================================================================
-- Section 3: Stage-2 Recovery, Full Two-Stage Soundness & G6 Orbit Kernel
-- ============================================================================

section CheonStage2

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Primitive `d`-th root `ζ = g ^ q1` satisfies `ζ ^ d = 1`. -/
theorem cheon_zeta_pow_d (g : ZMod r) (hg : g ≠ 0) (d q1 : ℕ) (hdq : d * q1 = r - 1) :
    (g ^ q1) ^ d = 1 := by
  rw [← pow_mul, mul_comm q1 d, hdq]
  exact ZMod.pow_card_sub_one_eq_one hg

/-- **Stage-2 BSGS Collision Soundness**:
    Given `P' = [g^k0]P`, `ζ = g^q1`, and `Q = [n]P`, if `[ζ^b]P' = [(ζ^m2)⁻¹ ^ a]Q`,
    then `n_rec := g ^ (k0 + (a * m2 + b) * q1)` equals `n` exactly and satisfies BOTH
    `[n_rec]P = Q` and `[n_rec^d]P = [n^d]P`! -/
theorem cheon_stage2_bsgs_collision (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (g n : ZMod r) (hg : g ≠ 0) (d q1 k0 m2 a b : ℕ)
    (hcoll : ecMul ((g ^ q1) ^ b) (ecMul (g ^ k0) P) =
             ecMul ((((g ^ q1) ^ m2)⁻¹) ^ a) (ecMul n P)) :
    let n_rec := g ^ (k0 + (a * m2 + b) * q1)
    n_rec = n ∧ ecMul n_rec P = ecMul n P ∧ ecMul (n_rec ^ d) P = ecMul (n ^ d) P := by
  rw [← ecMul_mul P hordP, ← ecMul_mul P hordP] at hcoll
  have hsc := ecMul_injective P hordP hP hcoll
  have hzm_ne : (g ^ q1) ^ m2 ≠ 0 := pow_ne_zero m2 (pow_ne_zero q1 hg)
  have hinv : (((g ^ q1) ^ m2)⁻¹) ^ a * ((g ^ q1) ^ m2) ^ a = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hzm_ne, one_pow]
  have hn : g ^ (k0 + (a * m2 + b) * q1) = n := by
    calc g ^ (k0 + (a * m2 + b) * q1)
        = (g ^ q1) ^ b * g ^ k0 * ((g ^ q1) ^ m2) ^ a := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          congr 1; ring
      _ = ((((g ^ q1) ^ m2)⁻¹) ^ a * n) * ((g ^ q1) ^ m2) ^ a := by rw [hsc]
      _ = n := by rw [mul_comm ((((g ^ q1) ^ m2)⁻¹) ^ a), mul_assoc, hinv, mul_one]
  exact ⟨hn, by rw [hn], by rw [hn]⟩

/-- **Stage-2 Completeness**:
    Whenever `n = g ^ (k0 + (a * m2 + b) * q1)`, the Stage-2 baby step `[ζ^b]([g^k0]P)` and
    giant step `[(ζ^m2)⁻¹ ^ a]([n]P)` ALWAYS collide! -/
theorem cheon_stage2_completeness (P : G) (hordP : r • P = 0)
    (g : ZMod r) (hg : g ≠ 0) (q1 k0 m2 a b : ℕ) :
    let n := g ^ (k0 + (a * m2 + b) * q1)
    ecMul ((g ^ q1) ^ b) (ecMul (g ^ k0) P) =
    ecMul ((((g ^ q1) ^ m2)⁻¹) ^ a) (ecMul n P) := by
  dsimp only
  rw [← ecMul_mul P hordP, ← ecMul_mul P hordP]
  congr 1
  have hzm_ne : (g ^ q1) ^ m2 ≠ 0 := pow_ne_zero m2 (pow_ne_zero q1 hg)
  have hinv : (((g ^ q1) ^ m2)⁻¹) ^ a * ((g ^ q1) ^ m2) ^ a = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hzm_ne, one_pow]
  have hsplit : g ^ (k0 + (a * m2 + b) * q1) = ((g ^ q1) ^ m2) ^ a * ((g ^ q1) ^ b * g ^ k0) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; ring
  rw [hsplit, ← mul_assoc, hinv, one_mul]

/-- **End-to-End Two-Stage Cheon Recovery Soundness**:
    Given a Stage-1 BSGS collision `(i, j)` against `Q_d = [n^d]P` (yielding `k0 = i * m1 + j`)
    and a Stage-2 BSGS collision `(a, b)` against `Q = [n]P` with base `P' = [g^k0]P`
    (yielding `k1 = a * m2 + b`), the reconstructed scalar `n_rec = g ^ (k0 + k1 * q1)` equals `n`
    and satisfies BOTH `[n_rec]P = Q` AND `[n_rec^d]P = Q_d`! -/
theorem cheon_two_stage_full_recovery (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (g n : ZMod r) (hg : g ≠ 0) (d q1 m1 i j m2 a b : ℕ) (hdq : d * q1 = r - 1)
    (hstage1 : ecMul (g ^ (d * j)) P = ecMul (((g ^ (d * m1))⁻¹) ^ i) (ecMul (n ^ d) P))
    (hstage2 : ecMul ((g ^ q1) ^ b) (ecMul (g ^ (i * m1 + j)) P) =
               ecMul ((((g ^ q1) ^ m2)⁻¹) ^ a) (ecMul n P)) :
    let k0 := i * m1 + j
    let k1 := a * m2 + b
    let n_rec := g ^ (k0 + k1 * q1)
    n_rec = n ∧ ecMul n_rec P = ecMul n P ∧
    ecMul (n_rec ^ d) P = ecMul (n ^ d) P ∧
    ecMul (g ^ (d * k0)) P = ecMul (n ^ d) P := by
  have h1 := cheon_stage1_bsgs_collision P hordP hP g n hg d m1 i j hstage1
  have h2 := cheon_stage2_bsgs_collision P hordP hP g n hg d q1 (i * m1 + j) m2 a b hstage2
  exact ⟨h2.1, h2.2.1, h2.2.2, h1.2⟩

/-- **`G_6` Automorphism Kernel at `d = 6`**:
    For ANY `G_6` automorphism scalar `u` (`u^6 = 1`, e.g. `±1, ±lam, ±lam^2`), multiplying `n`
    by `u` leaves the auxiliary input `Q_6 = [n^6]P` invariant: `(u * n)^6 = n^6`. -/
theorem cheon_g6_d6_kernel (P : G) (u n : ZMod r) (hu : u ^ 6 = 1) :
    (u * n) ^ 6 = n ^ 6 ∧ ecMul ((u * n) ^ 6) P = ecMul (n ^ 6) P := by
  have h6 : (u * n) ^ 6 = n ^ 6 := by rw [mul_pow, hu, one_mul]
  exact ⟨h6, by rw [h6]⟩

omit [Fact r.Prime] in
/-- **BSGS Grid Coverage & Complexity Budget**:
    Choosing `m1 = Nat.sqrt q1 + 1` and `m2 = Nat.sqrt d + 1` guarantees `q1 < m1 * m1` and
    `d < m2 * m2` (so every `k0 < q1` and `k1 < d` has a valid BSGS decomposition) with total
    worst-case BSGS steps `2 * (m1 + m2) = 2 * (Nat.sqrt q1 + Nat.sqrt d) + 4`. -/
theorem cheon_bsgs_grid_coverage (q1 d : ℕ) :
    let m1 := Nat.sqrt q1 + 1
    let m2 := Nat.sqrt d + 1
    q1 < m1 * m1 ∧ d < m2 * m2 ∧
    2 * (m1 + m2) = 2 * (Nat.sqrt q1 + Nat.sqrt d) + 4 := by
  refine ⟨Nat.lt_succ_sqrt q1, Nat.lt_succ_sqrt d, by ring⟩

end CheonStage2

end CheonAuxInputRecovery
