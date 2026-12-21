import Mathlib

/-!
# Catalano-Fiore (PKC 2013) Pairing Vector Commitments (CDH-VC) in Lean 4
# Position-Opening Completeness, O(1) Homomorphic Commitment & Proof Updates,
# Constructive Square-CDH Position-Binding Extraction, Batch Subvector Proofs,
# & Exact Zero-TVD Blinded Vector Hiding

Standalone Lean 4 + Mathlib formalization over Type-III prime-order bilinear groups
`(G1, G2, GT)` with additive pairing `e : G1 → G2 → GT`, prime order `r`:

1. **Type-III Prime-Order Bilinear Group Core**:
   - `ecMul` scalar/sum laws, `ecMul_injective`, `Type3BilinearGroup`,
     `e_zero_left/right`, `e_ecMul_left/right/both`, `e_order_T`, `e_target_injective`.
2. **Catalano-Fiore CDH Vector Commitments (`q` slots `Fin q`)**:
   - Public parameters from trapdoor `z : Fin q → ZMod r`:
     `h_i = [z_i]P1`, `h_{i,j} = [z_i * z_j]P1` (`i ≠ j`), `H_i = [z_i]P2`,
   - Vector commitment `vcCommit m = ∑ i : Fin q, [m_i] h_i`,
   - Opening proof at position `i`: `vcOpen m i = ∑ j ∈ univ.erase i, [m_j] h_{i, j}`,
   - Single-pairing verification `e(C - [m_i]h_i, H_i) = e(Λ_i, P2)` completeness
     (`cf_vc_opening_completeness`),
   - Exact uniqueness of opening proof via pairing non-degeneracy (`cf_vc_proof_unique`).
3. **O(1) Homomorphic Position Updates (Without Re-Committing All `q` Slots)**:
   - Updating slot `k` by `δ` (`m' = Function.update m k (m k + δ)`):
     - `C' = C + [δ] h_k` (`cf_vc_update_commit_correct`),
     - For `i ≠ k`: `Λ'_i = Λ_i + [δ] h_{i, k}` (`cf_vc_update_proof_other_correct`),
     - For `i = k`: `Λ'_k = Λ_k` unchanged (`cf_vc_update_proof_same_unchanged`),
     - Updated commitment and proof pass `vcVerify` (`cf_vc_update_verifies`).
4. **Constructive Square-CDH Position-Binding Extraction (`[z_i^2]P1`)**:
   - From ANY double opening of the same commitment `C` at position `i` to two distinct values
     `m ≠ m'` with valid proofs `(Λ, Λ')`, explicitly extracts **`[z_i^2]P1 = [(m' - m)⁻¹](Λ - Λ')`**
     (proving position binding tightly reduces to Square-CDH = CDH in `G1`!)
     (`cf_vc_position_binding_square_cdh_extraction`).
5. **Subvector Batch Proofs & Zero-TVD Blinded Hiding**:
   - Single-pairing batch verification for any subset `S : Finset (Fin q)` (`cf_vc_batch_completeness`),
   - Exact zero-TVD hiding when slot `k0` carries a uniform blinding scalar (`z k0 ≠ 0`)
     (`cf_vc_blinded_zero_tvd_hiding`).

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace CatalanoFioreVC

open Finset
open scoped Classical

-- ============================================================================
-- Section 1: Type-III Prime-Order Bilinear Group Core
-- ============================================================================

section BilinearCore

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

theorem ecMul_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod r) (Q : G) (hord : r • Q = 0) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  induction s using Finset.induction_on with
  | empty => simp [ecMul_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ecMul_add Q hord, ih]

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

/-- Type-III prime-order non-degenerate bilinear group `(G1, G2, GT)`. -/
structure Type3BilinearGroup (r : ℕ) [Fact r.Prime]
    (G1 G2 GT : Type*) [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT] where
  P1 : G1
  P2 : G2
  hord1 : r • P1 = 0
  hord2 : r • P2 = 0
  e : G1 → G2 → GT
  e_add_left : ∀ X Y Z, e (X + Y) Z = e X Z + e Y Z
  e_add_right : ∀ X Y Z, e X (Y + Z) = e X Y + e X Z
  hGT : e P1 P2 ≠ 0

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

theorem e_zero_left (bg : Type3BilinearGroup r G1 G2 GT) (Y : G2) : bg.e 0 Y = 0 := by
  have h := bg.e_add_left 0 0 Y
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem e_zero_right (bg : Type3BilinearGroup r G1 G2 GT) (X : G1) : bg.e X 0 = 0 := by
  have h := bg.e_add_right X 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem e_neg_left (bg : Type3BilinearGroup r G1 G2 GT) (X : G1) (Y : G2) :
    bg.e (-X) Y = -bg.e X Y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← bg.e_add_left, neg_add_cancel, e_zero_left]

theorem e_sub_left (bg : Type3BilinearGroup r G1 G2 GT) (X1 X2 : G1) (Y : G2) :
    bg.e (X1 - X2) Y = bg.e X1 Y - bg.e X2 Y := by
  rw [sub_eq_add_neg, bg.e_add_left, e_neg_left, ← sub_eq_add_neg]

theorem e_nsmul_left (bg : Type3BilinearGroup r G1 G2 GT) (n : ℕ) (X : G1) (Y : G2) :
    bg.e (n • X) Y = n • bg.e X Y := by
  induction n with
  | zero => simp [e_zero_left]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_left, ih]

theorem e_nsmul_right (bg : Type3BilinearGroup r G1 G2 GT) (n : ℕ) (X : G1) (Y : G2) :
    bg.e X (n • Y) = n • bg.e X Y := by
  induction n with
  | zero => simp [e_zero_right]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_right, ih]

theorem e_order_T (bg : Type3BilinearGroup r G1 G2 GT) : r • bg.e bg.P1 bg.P2 = 0 := by
  rw [← e_nsmul_left bg r bg.P1 bg.P2, bg.hord1, e_zero_left]

theorem e_ecMul_left (bg : Type3BilinearGroup r G1 G2 GT) (a : ZMod r) (X : G1) (Y : G2) :
    bg.e (ecMul a X) Y = ecMul a (bg.e X Y) :=
  e_nsmul_left bg a.val X Y

theorem e_ecMul_right (bg : Type3BilinearGroup r G1 G2 GT) (b : ZMod r) (X : G1) (Y : G2) :
    bg.e X (ecMul b Y) = ecMul b (bg.e X Y) :=
  e_nsmul_right bg b.val X Y

theorem e_ecMul_both (bg : Type3BilinearGroup r G1 G2 GT) (a b : ZMod r) :
    bg.e (ecMul a bg.P1) (ecMul b bg.P2) = ecMul (a * b) (bg.e bg.P1 bg.P2) := by
  rw [e_ecMul_left, e_ecMul_right, ← ecMul_mul (bg.e bg.P1 bg.P2) (e_order_T bg) a b]

theorem e_target_injective (bg : Type3BilinearGroup r G1 G2 GT) :
    Function.Injective (fun a : ZMod r => ecMul a (bg.e bg.P1 bg.P2)) :=
  ecMul_injective (bg.e bg.P1 bg.P2) (e_order_T bg) bg.hGT

end BilinearCore

-- ============================================================================
-- Section 2: Catalano-Fiore CDH Vector Commitments & Opening Completeness
-- ============================================================================

section CatalanoFioreCore

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Public parameter `h_i = [z_i]P1`. -/
def vcH1 {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT) (z : Fin q → ZMod r) (i : Fin q) : G1 :=
  ecMul (z i) bg.P1

/-- Public parameter `h_{i,j} = [z_i * z_j]P1`. -/
def vcH12 {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT) (z : Fin q → ZMod r) (i j : Fin q) : G1 :=
  ecMul (z i * z j) bg.P1

/-- Public parameter `H_i = [z_i]P2`. -/
def vcH2 {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT) (z : Fin q → ZMod r) (i : Fin q) : G2 :=
  ecMul (z i) bg.P2

/-- Vector commitment `C = ∑_i [m_i] h_i`. -/
def vcCommit {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT) (z m : Fin q → ZMod r) : G1 :=
  ∑ i : Fin q, ecMul (m i) (vcH1 bg z i)

/-- Opening proof at position `i`: `Λ_i = ∑_{j ≠ i} [m_j] h_{i, j}`. -/
def vcOpen {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT) (z m : Fin q → ZMod r) (i : Fin q) : G1 :=
  ∑ j ∈ Finset.univ.erase i, ecMul (m j) (vcH12 bg z i j)

/-- Single-pairing verification predicate: `e(C - [m_i]h_i, H_i) = e(Λ_i, P2)`. -/
def vcVerify {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT) (z : Fin q → ZMod r)
    (C : G1) (i : Fin q) (mi : ZMod r) (Λ : G1) : Prop :=
  bg.e (C - ecMul mi (vcH1 bg z i)) (vcH2 bg z i) = bg.e Λ bg.P2

/-- Helper: `vcCommit` collapses to `[∑_j m_j * z_j] P1`. -/
theorem vcCommit_eq {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT) (z m : Fin q → ZMod r) :
    vcCommit bg z m = ecMul (∑ j : Fin q, m j * z j) bg.P1 := by
  unfold vcCommit vcH1
  rw [ecMul_sum Finset.univ _ bg.P1 bg.hord1]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact (ecMul_mul bg.P1 bg.hord1 (m j) (z j)).symm

/-- Helper: `vcOpen` collapses to `[z_i * ∑_{j ≠ i} m_j * z_j] P1`. -/
theorem vcOpen_eq {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT) (z m : Fin q → ZMod r) (i : Fin q) :
    vcOpen bg z m i = ecMul ((∑ j ∈ Finset.univ.erase i, m j * z j) * z i) bg.P1 := by
  unfold vcOpen vcH12
  rw [Finset.sum_mul, ecMul_sum (Finset.univ.erase i) _ bg.P1 bg.hord1]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← ecMul_mul bg.P1 bg.hord1 (m j) (z i * z j)]
  congr 1
  ring

/-- **Catalano-Fiore Opening Completeness**:
    Every honest vector commitment `vcCommit bg z m` with opening proof `vcOpen bg z m i`
    passes the single-pairing check `vcVerify` at every slot `i : Fin q`! -/
theorem cf_vc_opening_completeness {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (z m : Fin q → ZMod r) (i : Fin q) :
    vcVerify bg z (vcCommit bg z m) i (m i) (vcOpen bg z m i) := by
  unfold vcVerify vcH1 vcH2
  rw [vcCommit_eq bg z m, vcOpen_eq bg z m i,
      ← ecMul_mul bg.P1 bg.hord1 (m i) (z i), ← ecMul_sub bg.P1 bg.hord1,
      e_ecMul_both, e_ecMul_left]
  congr 1
  have hsum : (∑ j : Fin q, m j * z j) = m i * z i + ∑ j ∈ Finset.univ.erase i, m j * z j :=
    (Finset.add_sum_erase Finset.univ (fun j => m j * z j) (Finset.mem_univ i)).symm
  rw [hsum]
  ring

/-- **Opening Proof Scalar Uniqueness**:
    Any passing proof `Λ = [lam]P1` for `C = [c]P1` at `(i, mi)` has unique scalar
    `lam = (c - mi * z_i) * z_i`. -/
theorem cf_vc_proof_unique {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (z : Fin q → ZMod r) (c mi lam : ZMod r) (i : Fin q)
    (hver : vcVerify bg z (ecMul c bg.P1) i mi (ecMul lam bg.P1)) :
    lam = (c - mi * z i) * z i := by
  unfold vcVerify vcH1 vcH2 at hver
  rw [← ecMul_mul bg.P1 bg.hord1 mi (z i), ← ecMul_sub bg.P1 bg.hord1,
      e_ecMul_both, e_ecMul_left] at hver
  exact (e_target_injective bg hver).symm

end CatalanoFioreCore

-- ============================================================================
-- Section 3: O(1) Homomorphic Position Updates
-- ============================================================================

section HomomorphicUpdates

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- **O(1) Homomorphic Commitment Update**:
    Updating `m k ↦ m k + δ` updates `C ↦ C + [δ] h_k` in a single scalar multiplication! -/
theorem cf_vc_update_commit_correct {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (z m : Fin q → ZMod r) (k : Fin q) (δ : ZMod r) :
    vcCommit bg z (Function.update m k (m k + δ)) =
    vcCommit bg z m + ecMul δ (vcH1 bg z k) := by
  rw [vcCommit_eq bg z _, vcCommit_eq bg z m]
  unfold vcH1
  rw [← ecMul_mul bg.P1 bg.hord1 δ (z k), ← ecMul_add bg.P1 bg.hord1]
  congr 1
  have hL : (∑ j : Fin q, Function.update m k (m k + δ) j * z j) =
      (m k + δ) * z k + ∑ j ∈ Finset.univ.erase k, Function.update m k (m k + δ) j * z j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => Function.update m k (m k + δ) j * z j) (Finset.mem_univ k)]
    simp
  have hR : (∑ j : Fin q, m j * z j) =
      m k * z k + ∑ j ∈ Finset.univ.erase k, m j * z j :=
    (Finset.add_sum_erase Finset.univ (fun j => m j * z j) (Finset.mem_univ k)).symm
  have her :
      (∑ j ∈ Finset.univ.erase k, Function.update m k (m k + δ) j * z j) =
      ∑ j ∈ Finset.univ.erase k, m j * z j := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hjk]
  rw [hL, hR, her]
  ring

/-- **O(1) Homomorphic Proof Update (Other Position `i ≠ k`)**:
    When slot `k` changes by `δ`, every other position `i ≠ k` updates its opening proof via
    `Λ'_i = Λ_i + [δ] h_{i, k}` in O(1)! -/
theorem cf_vc_update_proof_other_correct {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (z m : Fin q → ZMod r) (i k : Fin q) (hik : i ≠ k) (δ : ZMod r) :
    vcOpen bg z (Function.update m k (m k + δ)) i =
    vcOpen bg z m i + ecMul δ (vcH12 bg z i k) := by
  rw [vcOpen_eq bg z _ i, vcOpen_eq bg z m i]
  unfold vcH12
  rw [← ecMul_mul bg.P1 bg.hord1 δ (z i * z k), ← ecMul_add bg.P1 bg.hord1]
  congr 1
  have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
  have hL :
      (∑ j ∈ Finset.univ.erase i, Function.update m k (m k + δ) j * z j) =
      (m k + δ) * z k +
        ∑ j ∈ (Finset.univ.erase i).erase k, Function.update m k (m k + δ) j * z j := by
    rw [← Finset.add_sum_erase (Finset.univ.erase i)
          (fun j => Function.update m k (m k + δ) j * z j) hk_mem]
    simp
  have hR :
      (∑ j ∈ Finset.univ.erase i, m j * z j) =
      m k * z k + ∑ j ∈ (Finset.univ.erase i).erase k, m j * z j :=
    (Finset.add_sum_erase (Finset.univ.erase i) (fun j => m j * z j) hk_mem).symm
  have her :
      (∑ j ∈ (Finset.univ.erase i).erase k, Function.update m k (m k + δ) j * z j) =
      ∑ j ∈ (Finset.univ.erase i).erase k, m j * z j := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hjk]
  rw [hL, hR, her]
  ring

/-- **O(1) Homomorphic Proof Update (Same Position `i = k`)**:
    Updating slot `k` leaves position `k`'s own opening proof `Λ_k` COMPLETELY UNCHANGED! -/
theorem cf_vc_update_proof_same_unchanged {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (z m : Fin q → ZMod r) (k : Fin q) (δ : ZMod r) :
    vcOpen bg z (Function.update m k (m k + δ)) k = vcOpen bg z m k := by
  unfold vcOpen
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  simp [Function.update_of_ne hjk]

/-- Updated commitment + updated proof pass `vcVerify` for all positions `i`. -/
theorem cf_vc_update_verifies {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (z m : Fin q → ZMod r) (i k : Fin q) (hik : i ≠ k) (δ : ZMod r) :
    vcVerify bg z (vcCommit bg z m + ecMul δ (vcH1 bg z k)) i (m i)
      (vcOpen bg z m i + ecMul δ (vcH12 bg z i k)) := by
  rw [← cf_vc_update_commit_correct bg z m k δ, ← cf_vc_update_proof_other_correct bg z m i k hik δ]
  have hmi : Function.update m k (m k + δ) i = m i := Function.update_of_ne hik _ _
  rw [← hmi]
  exact cf_vc_opening_completeness bg z (Function.update m k (m k + δ)) i

end HomomorphicUpdates

-- ============================================================================
-- Section 4: Constructive Square-CDH Position-Binding Extraction, Batching & Hiding
-- ============================================================================

section PositionBindingAndHiding

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- **Constructive Square-CDH Position-Binding Extraction (`[z_i^2] P1`)**:
    If ANY adversary opens the SAME commitment `C` at position `i` to TWO DISTINCT values
    `m1 ≠ m2` with valid pairing proofs `Λ1 = [lam1]P1` and `Λ2 = [lam2]P1`, then
    `[(m2 - m1)⁻¹](Λ1 - Λ2) = [z_i ^ 2] P1` — directly solving Square-CDH in `G1`! -/
theorem cf_vc_position_binding_square_cdh_extraction {q : ℕ}
    (bg : Type3BilinearGroup r G1 G2 GT) (z : Fin q → ZMod r)
    (C : G1) (i : Fin q) (m1 m2 lam1 lam2 : ZMod r) (hne : m1 ≠ m2)
    (hv1 : vcVerify bg z C i m1 (ecMul lam1 bg.P1))
    (hv2 : vcVerify bg z C i m2 (ecMul lam2 bg.P1)) :
    ecMul (m2 - m1)⁻¹ (ecMul lam1 bg.P1 - ecMul lam2 bg.P1) = ecMul (z i ^ 2) bg.P1 := by
  have hdiff_ne : m2 - m1 ≠ 0 := sub_ne_zero.mpr hne.symm
  unfold vcVerify vcH1 vcH2 at hv1 hv2
  have heq : bg.e ((C - ecMul m1 (ecMul (z i) bg.P1)) - (C - ecMul m2 (ecMul (z i) bg.P1)))
      (ecMul (z i) bg.P2) =
      bg.e (ecMul lam1 bg.P1 - ecMul lam2 bg.P1) bg.P2 := by
    rw [e_sub_left bg (C - ecMul m1 (ecMul (z i) bg.P1)) (C - ecMul m2 (ecMul (z i) bg.P1)),
        e_sub_left bg (ecMul lam1 bg.P1) (ecMul lam2 bg.P1), hv1, hv2]
  have hCcancel : (C - ecMul m1 (ecMul (z i) bg.P1)) - (C - ecMul m2 (ecMul (z i) bg.P1)) =
      ecMul ((m2 - m1) * z i) bg.P1 := by
    rw [← ecMul_mul bg.P1 bg.hord1 m1 (z i), ← ecMul_mul bg.P1 bg.hord1 m2 (z i),
        sub_mul, ecMul_sub bg.P1 bg.hord1]
    abel
  rw [hCcancel, ← ecMul_sub bg.P1 bg.hord1, e_ecMul_both, e_ecMul_left] at heq
  have hsc : (m2 - m1) * z i * z i = lam1 - lam2 := e_target_injective bg heq
  rw [← ecMul_sub bg.P1 bg.hord1, ← ecMul_mul bg.P1 bg.hord1]
  congr 1
  calc (m2 - m1)⁻¹ * (lam1 - lam2)
      = (m2 - m1)⁻¹ * ((m2 - m1) * z i * z i) := by rw [← hsc]
    _ = ((m2 - m1)⁻¹ * (m2 - m1)) * (z i ^ 2) := by ring
    _ = z i ^ 2 := by rw [inv_mul_cancel₀ hdiff_ne, one_mul]

/-- **Single-Pairing Batch Subvector Opening Completeness (`S : Finset (Fin q)`)**:
    Given random weights `w : Fin q → ZMod r` on a queried subset `S`, summing the weighted
    proofs `Λ_S = ∑ i ∈ S, [w_i] Λ_i` satisfies
    `∑ i ∈ S, [w_i] e(C - [m_i]h_i, H_i) = e(Λ_S, P2)` in a single right-hand pairing! -/
theorem cf_vc_batch_completeness {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (z m w : Fin q → ZMod r) (S : Finset (Fin q)) :
    (∑ i ∈ S, ecMul (w i) (bg.e (vcCommit bg z m - ecMul (m i) (vcH1 bg z i)) (vcH2 bg z i))) =
    bg.e (∑ i ∈ S, ecMul (w i) (vcOpen bg z m i)) bg.P2 := by
  induction S using Finset.induction_on with
  | empty => simp [e_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bg.e_add_left, ih, e_ecMul_left,
        cf_vc_opening_completeness bg z m a]

/-- **Exact Zero-TVD Blinded Vector Commitment Hiding**:
    Reserving slot `k0` (`z k0 ≠ 0`) as a uniform blinding scalar `b ∈ ZMod r`, ANY two vectors
    `m0, m1 : Fin q → ZMod r` produce IDENTICAL commitment distributions (`TVD = 0` in `ℚ`)! -/
theorem cf_vc_blinded_zero_tvd_hiding {q : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (z m0 m1 : Fin q → ZMod r) (k0 : Fin q) (hzk : z k0 ≠ 0) (D : G1 → Bool) :
    |(((Finset.univ.filter (fun b : ZMod r =>
        D (vcCommit bg z (Function.update m0 k0 b)) = true)).card : ℚ) / (r : ℚ)) -
     (((Finset.univ.filter (fun b : ZMod r =>
        D (vcCommit bg z (Function.update m1 k0 b)) = true)).card : ℚ) / (r : ℚ))| = 0 := by
  let rest0 : ZMod r := ∑ j ∈ Finset.univ.erase k0, m0 j * z j
  let rest1 : ZMod r := ∑ j ∈ Finset.univ.erase k0, m1 j * z j
  let shift : ZMod r := (rest0 - rest1) * (z k0)⁻¹
  have hupd_eq : ∀ (m : Fin q → ZMod r) (b : ZMod r),
      vcCommit bg z (Function.update m k0 b) =
      ecMul (b * z k0 + ∑ j ∈ Finset.univ.erase k0, m j * z j) bg.P1 := by
    intro m b
    rw [vcCommit_eq bg z _]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ (fun j => Function.update m k0 b j * z j) (Finset.mem_univ k0)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjk : j ≠ k0 := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hjk]
  have hcard :
      (Finset.univ.filter (fun b : ZMod r =>
        D (vcCommit bg z (Function.update m0 k0 b)) = true)).card =
      (Finset.univ.filter (fun b : ZMod r =>
        D (vcCommit bg z (Function.update m1 k0 b)) = true)).card := by
    refine Finset.card_bij (fun b _ => b + shift) ?_ ?_ ?_
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨_, hDb⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hupd_eq m1 (b + shift)]
      rw [hupd_eq m0 b] at hDb
      have harg : (b + shift) * z k0 + rest1 = b * z k0 + rest0 := by
        dsimp only [shift]
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hzk, mul_one]
        ring
      change D (ecMul ((b + shift) * z k0 + rest1) bg.P1) = true
      rw [harg]
      exact hDb
    · intro u _ v _ huv; exact add_right_cancel huv
    · intro b' hb'
      rcases Finset.mem_filter.mp hb' with ⟨_, hDb'⟩
      refine ⟨b' - shift, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
      rw [hupd_eq m0 (b' - shift)]
      rw [hupd_eq m1 b'] at hDb'
      have harg : (b' - shift) * z k0 + rest0 = b' * z k0 + rest1 := by
        dsimp only [shift]
        rw [sub_mul, mul_assoc, inv_mul_cancel₀ hzk, mul_one]
        ring
      change D (ecMul ((b' - shift) * z k0 + rest0) bg.P1) = true
      rw [harg]
      exact hDb'
  rw [hcard, sub_self, abs_zero]

end PositionBindingAndHiding

end CatalanoFioreVC
