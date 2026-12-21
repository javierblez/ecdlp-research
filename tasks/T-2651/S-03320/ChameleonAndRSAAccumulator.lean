import Mathlib

/-!
# Krawczyk-Rabin (NDSS 2000) Chameleon Hash Functions &
# Benaloh-de Mare (1993) / Boneh-Bünz-Fisch (CRYPTO 2019) RSA Accumulators in Lean 4 + Mathlib

Self-contained machine-checked formalization of trapdoor chameleon hashes and constant-size
universal RSA cryptographic accumulators:

1. **Krawczyk-Rabin (NDSS 2000) Chameleon Hash Functions**:
   - **Discrete-Log Chameleon Trapdoor Collision (`dlog_chameleon_trapdoor_collision`)**:
     in any vector space `[Module F G]` over a field `F` (modeling prime-order group `G ≅ F_q`),
     with public key `Y = x • P` (`x ≠ 0`), `H(m, r) = m • P + r • Y`, the trapdoor equation
     `r2 = r1 + (m1 - m2) / x` produces an EXACT collision `H(m2, r2) = H(m1, r1)` for ANY `m2`.
   - **Chameleon Collision → Exact Discrete-Log Extraction (`dlog_chameleon_collision_extracts_sk`)**:
     conversely, ANY collision `H(m1, r1) = H(m2, r2)` with `r1 ≠ r2` (and `P` non-torsion,
     `∀ a : F, a • P = 0 → a = 0`) extracts the EXACT secret key `(m1 - m2) / (r2 - r1) = x`!
   - **Shamir-Tauman RSA Chameleon Hash Trapdoor Collision (`rsa_chameleon_trapdoor_collision`)**:
     in any `[CommGroup G]` with `H_RSA(m, r) = J ^ m * r ^ e` and trapdoor `K` satisfying
     `K ^ (e : ℤ) = J`, setting `r2 = r1 * K ^ (m1 - m2)` produces `H_RSA(m2, r2) = H_RSA(m1, r1)`!

2. **Benaloh-de Mare (1993) & Boneh-Bünz-Fisch (CRYPTO 2019) RSA Accumulators** in any
   `[CommGroup G]` (modeling groups of unknown order `(ℤ/Nℤ)ˣ`):
   - **Membership Witness Completeness (`rsa_acc_membership_exact`)**:
     for `x ∈ S`, `W_x = rsaAcc g (S.erase x)` satisfies `W_x ^ x = rsaAcc g S`.
   - **Dynamic Insertion & Witness Update (`rsa_acc_insert_update_exact`)**:
     inserting `y ∉ S` updates `A' = A ^ y` and `W_x' = W_x ^ y` with `(W_x') ^ x = A'`.
   - **Li-Li-Xue (2007) / BBF (2019) Bézout Non-Membership Witness (`rsa_acc_nonmembership_bezout`)**:
     given Bézout integers `a * (∏ p ∈ S, p : ℤ) + b * (x : ℤ) = 1` and `d = g ^ b`,
     **`(rsaAcc g S) ^ a * d ^ (x : ℤ) = g`**!
   - **BBF (CRYPTO 2019) Constant-Size Batch Membership Witness (`rsa_acc_batch_membership`)**:
     for ANY subset `T ⊆ S`, the single group element `W_T = rsaAcc g (S \ T)` satisfies
     **`W_T ^ (∏ t ∈ T, t) = rsaAcc g S`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace ChameleonRSAAcc

/-! ### Section 1: Krawczyk-Rabin (NDSS 2000) Chameleon Hash Functions -/

/-- Discrete-log chameleon hash `H(m, r) = m • P + r • Y` in an `F`-module `G`. -/
def dlogCham {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P Y : G) (m r : F) : G :=
  m • P + r • Y

/-- **Discrete-Log Chameleon Hash Trapdoor Collision**:
    with public key `Y = x • P` (`x ≠ 0`), for ANY `(m1, r1)` and ANY target message `m2`,
    choosing `r2 = r1 + (m1 - m2) / x` yields an EXACT hash collision `H(m2, r2) = H(m1, r1)`! -/
theorem dlog_chameleon_trapdoor_collision {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P : G) (x m1 r1 m2 : F) (hx : x ≠ 0) :
    let Y : G := x • P
    let r2 : F := r1 + (m1 - m2) / x
    dlogCham P Y m2 r2 = dlogCham P Y m1 r1 := by
  intro Y r2
  dsimp only [dlogCham, Y, r2]
  rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
  congr 1
  field_simp [hx]
  ring

/-- **Chameleon Collision-Resistance → Exact Discrete-Log Extraction**:
    if `Y = x • P` (`∀ a : F, a • P = 0 → a = 0`), then ANY collision `H(m1, r1) = H(m2, r2)`
    with `r1 ≠ r2` directly recovers the exact trapdoor secret **`(m1 - m2) / (r2 - r1) = x`**! -/
theorem dlog_chameleon_collision_extracts_sk {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P : G) (hP : ∀ a : F, a • P = 0 → a = 0)
    (x m1 r1 m2 r2 : F) (hr : r1 ≠ r2)
    (hcoll : dlogCham P (x • P) m1 r1 = dlogCham P (x • P) m2 r2) :
    (m1 - m2) / (r2 - r1) = x := by
  unfold dlogCham at hcoll
  rw [smul_smul, smul_smul, ← add_smul, ← add_smul] at hcoll
  have hsub : ((m1 + r1 * x) - (m2 + r2 * x)) • P = 0 := by
    rw [sub_smul, hcoll, sub_self]
  have hzero : (m1 + r1 * x) - (m2 + r2 * x) = 0 := hP _ hsub
  have hne : r2 - r1 ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [div_eq_iff hne]
  linear_combination hzero

/-- **Shamir-Tauman RSA Chameleon Hash Trapdoor Collision**:
    in ANY commutative group `G` (modeling `(ℤ/Nℤ)ˣ`), with `H_RSA(m, r) = J ^ m * r ^ e`
    and secret `e`-th root `K` satisfying `K ^ (e : ℤ) = J`, for ANY integers `m1, m2 : ℤ`
    and `r1 : G`, setting `r2 = r1 * K ^ (m1 - m2)` satisfies `J ^ m2 * r2 ^ e = J ^ m1 * r1 ^ e`! -/
theorem rsa_chameleon_trapdoor_collision {G : Type*} [CommGroup G]
    (J K r1 : G) (e m1 m2 : ℤ) (htrap : K ^ e = J) :
    let r2 : G := r1 * K ^ (m1 - m2)
    J ^ m2 * r2 ^ e = J ^ m1 * r1 ^ e := by
  intro r2
  dsimp only [r2]
  rw [mul_zpow, ← zpow_mul, mul_comm (m1 - m2) e, zpow_mul, htrap]
  calc J ^ m2 * (r1 ^ e * J ^ (m1 - m2))
      = (J ^ m2 * J ^ (m1 - m2)) * r1 ^ e := by rw [mul_comm (r1 ^ e), ← mul_assoc]
    _ = J ^ (m2 + (m1 - m2)) * r1 ^ e := by rw [← zpow_add]
    _ = J ^ m1 * r1 ^ e := by congr 2; ring

/-! ### Section 2: Benaloh-de Mare (1993) & Boneh-Bünz-Fisch (CRYPTO 2019) RSA Accumulators -/

/-- RSA Cryptographic Accumulator of a finite set `S : Finset ℕ` from generator `g : G`:
    `rsaAcc g S = g ^ (∏ p ∈ S, p)`. -/
def rsaAcc {G : Type*} [CommGroup G] (g : G) (S : Finset ℕ) : G :=
  g ^ (∏ p ∈ S, p)

/-- **RSA Accumulator Exact Membership Witness Verification**:
    for any `x ∈ S`, the witness `W_x = rsaAcc g (S.erase x)` satisfies **`W_x ^ x = rsaAcc g S`**! -/
theorem rsa_acc_membership_exact {G : Type*} [CommGroup G]
    (g : G) (S : Finset ℕ) (x : ℕ) (hx : x ∈ S) :
    (rsaAcc g (S.erase x)) ^ x = rsaAcc g S := by
  unfold rsaAcc
  rw [← pow_mul, mul_comm, Finset.mul_prod_erase S (fun p => p) hx]

/-- **RSA Accumulator Dynamic Element Insertion & Witness Update**:
    inserting a fresh element `y ∉ S` updates the accumulator via `A' = A ^ y` AND updates
    any existing member `x ∈ S`'s witness via `W_x' = W_x ^ y` with `(W_x') ^ x = A'`! -/
theorem rsa_acc_insert_update_exact {G : Type*} [CommGroup G]
    (g : G) (S : Finset ℕ) (x y : ℕ) (hx : x ∈ S) (hy : y ∉ S) :
    rsaAcc g (insert y S) = (rsaAcc g S) ^ y ∧
    ((rsaAcc g (S.erase x)) ^ y) ^ x = rsaAcc g (insert y S) := by
  have hins : rsaAcc g (insert y S) = (rsaAcc g S) ^ y := by
    unfold rsaAcc
    rw [Finset.prod_insert hy, mul_comm, pow_mul]
  refine ⟨hins, ?_⟩
  rw [← pow_mul, mul_comm y x, pow_mul, rsa_acc_membership_exact g S x hx, hins]

/-- **Li-Li-Xue (2007) / Boneh-Bünz-Fisch (2019) Exact Bézout Non-Membership Witness**:
    given Bézout integers `a, b : ℤ` satisfying `a * (∏ p ∈ S, p : ℤ) + b * (x : ℤ) = 1`,
    setting `d = g ^ b`, the non-membership witness `(a, d)` satisfies
    **`(rsaAcc g S) ^ a * d ^ (x : ℤ) = g`**! -/
theorem rsa_acc_nonmembership_bezout {G : Type*} [CommGroup G]
    (g : G) (S : Finset ℕ) (x : ℕ) (a b : ℤ)
    (hbez : a * ((∏ p ∈ S, p : ℕ) : ℤ) + b * (x : ℤ) = 1) :
    let d : G := g ^ b
    (rsaAcc g S) ^ a * d ^ (x : ℤ) = g := by
  intro d
  dsimp only [rsaAcc, d]
  rw [← zpow_natCast g (∏ p ∈ S, p), ← zpow_mul, ← zpow_mul, ← zpow_add]
  have hexp : ((∏ p ∈ S, p : ℕ) : ℤ) * a + b * (x : ℤ) = 1 := by linear_combination hbez
  rw [hexp, zpow_one]

/-- **Boneh-Bünz-Fisch (CRYPTO 2019) Constant-Size Batch Membership Witness**:
    for ANY subset `T ⊆ S`, the single group element `W_T = rsaAcc g (S \ T)` authenticates
    ALL elements of `T` simultaneously: **`W_T ^ (∏ t ∈ T, t) = rsaAcc g S`**! -/
theorem rsa_acc_batch_membership {G : Type*} [CommGroup G]
    (g : G) (S T : Finset ℕ) (hTS : T ⊆ S) :
    (rsaAcc g (S \ T)) ^ (∏ t ∈ T, t) = rsaAcc g S := by
  unfold rsaAcc
  rw [← pow_mul, Finset.prod_sdiff hTS]

end ChameleonRSAAcc
