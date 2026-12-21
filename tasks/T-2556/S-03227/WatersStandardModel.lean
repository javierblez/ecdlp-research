import Mathlib

/-!
# Waters (EUROCRYPT 2005) Standard-Model IBE & Short Signatures in Lean 4
# Zero-ROM Algebraic Hash Programmability, Abort-Free Key Simulation, Zero-TVD Key
# Randomization, Constructive BDH/CDH Reductions, & Public Signature Re-Randomization

Standalone Lean 4 + Mathlib formalization over Type-III prime-order bilinear groups
`(G1, G2, GT)` with additive pairing `e : G1 → G2 → GT`, prime order `r`:

1. **Type-III Prime-Order Bilinear Group Core**:
   - `ecMul` scalar laws, `ecMul_sum`, `ecMul_injective`, `Type3BilinearGroup`,
     `e_zero_left/right`, `e_ecMul_left/right/both`, `e_sum_left`, `e_order_T`,
     `e_target_injective`.
2. **`n`-Bit Waters Standard-Model Algebraic Hash `F(id)` (Zero Random Oracle)**:
   - Public hash vector `(U0, U : Fin n → G1)`, `watersHash U0 U id = U0 + ∑ [id_i]U_i`.
   - Exact scalar evaluation (`waters_hash_eq_scalar`).
   - Standard-model programmability decomposition (`waters_hash_programmed_decomp`):
     with `U0 = [x0]B1 + [y0]P1` and `U_i = [x_i]B1 + [y_i]P1`,
     `F(id) = [J(id)]B1 + [K(id)]P1`.
   - Target-identity `B1`-cancellation (`waters_hash_target_cancel`): whenever `J(id*) = 0`,
     `F(id*) = [K(id*)]P1`.
3. **Waters (EUROCRYPT 2005) Standard-Model Identity-Based Encryption**:
   - Private key `watersKeyGen = ([a*b]P1 + [t]F(id), [t]P2)`,
     ciphertext `watersEnc = (M + [s]e(A1, B2), [s]P2, [s]F(id))`,
     decryption `watersDec = C1 - e(d1, C2) + e(C3, d2)`.
   - Exact decryption completeness (`waters_ibe_decryption_completeness`).
   - Additive ciphertext homomorphism (`waters_ibe_homomorphic_add`) & keyless ciphertext
     re-randomization (`waters_ibe_rerand_completeness`).
   - **Zero-ROM Abort-Free Key Simulation** (`waters_ibe_sim_keygen_eq_real`):
     when `J(id) ≠ 0`, `([-(K*J⁻¹)]A1 + [t']F(id), [-J⁻¹]A2 + [t']P2)` identically equals
     the real private key with effective randomness `t = t' - a * J⁻¹` — without knowing `[a*b]P1`!
   - Exact **Zero-TVD Key Randomization** (`waters_ibe_sim_key_zero_tvd`): simulated keys
     over uniform `t' ∈ ZMod r` have `TVD = 0` in `ℚ` against real keys!
   - **Constructive BDH Challenge Embedding** (`waters_ibe_bdh_challenge_real_eq_enc`) &
     exact zero-TVD ideal OTP hiding (`waters_ibe_ideal_zero_tvd_hiding`).
4. **Waters (EUROCRYPT 2005) Standard-Model Short Signatures**:
   - Signature `(σ1, σ2) = ([a*b]P1 + [t]F(m), [t]P2)`, pairing verification
     `e(σ1, P2) = e(A1, B2) + e(F(m), σ2)`.
   - Verification completeness (`waters_sig_completeness`) & non-degeneracy relation
     (`waters_sig_verify_iff_relation`).
   - **Constructive Zero-ROM CDH / Pairing-BDH Forgery Extraction**:
     when `J(m*) = 0`, ANY valid forgery `(σ1 = [s1]P1, σ2 = [s2]P2)` directly yields
     `s1 - K(m*) * s2 = a * b` (`waters_sig_forgery_scalar_cdh`) and target-group extraction
     `e(σ1, P2) - e(P1, [K(m*)]σ2) = [a*b]e(P1, P2)` (`waters_sig_forgery_target_extract`).
   - Public signature re-randomization completeness (`waters_sig_rerand_completeness`) &
     exact zero-TVD unlinkability (`waters_sig_rerand_zero_tvd`).

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace WatersStandardModel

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

omit [Fact r.Prime] in
theorem ecMul_point_add (a : ZMod r) (X Y : G) :
    ecMul a (X + Y) = ecMul a X + ecMul a Y := by
  simp only [ecMul, smul_add]

omit [Fact r.Prime] in
theorem ecMul_order (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    r • ecMul a Q = 0 := by
  simp only [ecMul]
  rw [← mul_nsmul, mul_comm, mul_nsmul, hord, nsmul_zero]

theorem ecMul_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod r) (Q : G) (hord : r • Q = 0) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  induction s using Finset.cons_induction with
  | empty => simp [ecMul_zero]
  | cons a t _ha ih => rw [Finset.sum_cons, Finset.sum_cons, ecMul_add Q hord, ih]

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

theorem e_target_injective (bg : Type3BilinearGroup r G1 G2 GT) (a b : ZMod r)
    (h : ecMul a (bg.e bg.P1 bg.P2) = ecMul b (bg.e bg.P1 bg.P2)) : a = b :=
  ecMul_injective (bg.e bg.P1 bg.P2) (e_order_T bg) bg.hGT h

end BilinearCore

-- ============================================================================
-- Section 2: Waters (2005) n-Bit Algebraic Hash & Zero-ROM Programmability
-- ============================================================================

section WatersHash

variable {r : ℕ} [Fact r.Prime]
variable {G1 : Type*} [AddCommGroup G1]

/-- `n`-bit Waters algebraic hash `F(id) = U0 + ∑_{i : Fin n} [id_i] U_i`. -/
def watersHash {n : ℕ} (U0 : G1) (U : Fin n → G1) (id : Fin n → ZMod r) : G1 :=
  U0 + ∑ i : Fin n, ecMul (id i) (U i)

/-- Scalar Waters hash `f(id) = u0 + ∑_{i : Fin n} id_i * u_i`. -/
def watersHashScalar {n : ℕ} (u0 : ZMod r) (u : Fin n → ZMod r) (id : Fin n → ZMod r) : ZMod r :=
  u0 + ∑ i : Fin n, id i * u i

theorem waters_hash_eq_scalar {n : ℕ} (P1 : G1) (hord1 : r • P1 = 0)
    (u0 : ZMod r) (u id : Fin n → ZMod r) :
    watersHash (ecMul u0 P1) (fun i => ecMul (u i) P1) id =
      ecMul (watersHashScalar u0 u id) P1 := by
  dsimp only [watersHash, watersHashScalar]
  rw [ecMul_add P1 hord1, ecMul_sum Finset.univ _ P1 hord1]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [ecMul_mul P1 hord1]

/-- Waters programming linear functions `J(id)` (coefficient of `B1 = [b]P1`) and `K(id)`
    (coefficient of `P1`). -/
def watersJ {n : ℕ} (x0 : ZMod r) (x id : Fin n → ZMod r) : ZMod r :=
  x0 + ∑ i : Fin n, id i * x i

def watersK {n : ℕ} (y0 : ZMod r) (y id : Fin n → ZMod r) : ZMod r :=
  y0 + ∑ i : Fin n, id i * y i

/-- **Waters Zero-ROM Programmability Decomposition**:
    When `U0 = [x0]B1 + [y0]P1` and `U_i = [x_i]B1 + [y_i]P1` (`B1 = [b]P1`),
    `watersHash U0 U id = [J(id)]B1 + [K(id)]P1 = [J(id)*b + K(id)]P1`. -/
theorem waters_hash_programmed_decomp {n : ℕ} (P1 : G1) (hord1 : r • P1 = 0)
    (b x0 y0 : ZMod r) (x y id : Fin n → ZMod r) :
    let B1 := ecMul b P1
    let U0 := ecMul x0 B1 + ecMul y0 P1
    let U := fun i => ecMul (x i) B1 + ecMul (y i) P1
    watersHash U0 U id = ecMul (watersJ x0 x id) B1 + ecMul (watersK y0 y id) P1 := by
  dsimp only [watersHash, watersJ, watersK]
  have hordB : r • ecMul b P1 = 0 := ecMul_order P1 hord1 b
  have hterm :
      (∑ i : Fin n, ecMul (id i) (ecMul (x i) (ecMul b P1) + ecMul (y i) P1)) =
      (∑ i : Fin n, ecMul (id i * x i) (ecMul b P1)) +
      (∑ i : Fin n, ecMul (id i * y i) P1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [ecMul_point_add, ecMul_mul (ecMul b P1) hordB, ecMul_mul P1 hord1]
  rw [hterm, ecMul_add (ecMul b P1) hordB, ecMul_add P1 hord1,
      ecMul_sum Finset.univ _ (ecMul b P1) hordB, ecMul_sum Finset.univ _ P1 hord1]
  abel

/-- **Target-Identity `B1`-Cancellation**:
    Whenever `J(id*) = 0`, `watersHash U0 U id* = [K(id*)]P1` (independent of `b`!). -/
theorem waters_hash_target_cancel {n : ℕ} (P1 : G1) (hord1 : r • P1 = 0)
    (b x0 y0 : ZMod r) (x y idStar : Fin n → ZMod r)
    (hJ0 : watersJ x0 x idStar = 0) :
    let B1 := ecMul b P1
    let U0 := ecMul x0 B1 + ecMul y0 P1
    let U := fun i => ecMul (x i) B1 + ecMul (y i) P1
    watersHash U0 U idStar = ecMul (watersK y0 y idStar) P1 := by
  dsimp only
  rw [waters_hash_programmed_decomp P1 hord1 b x0 y0 x y idStar, hJ0, ecMul_zero, zero_add]

end WatersHash

-- ============================================================================
-- Section 3: Waters (EUROCRYPT 2005) Standard-Model IBE
-- ============================================================================

section WatersIBE

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Waters IBE private key for `F_id = watersHash U0 U id`:
    `d = (d1, d2) = ([a * b]P1 + [t]F_id, [t]P2)`. -/
def watersKeyGen (bg : Type3BilinearGroup r G1 G2 GT) (a b : ZMod r) (F_id : G1) (t : ZMod r) :
    G1 × G2 :=
  (ecMul (a * b) bg.P1 + ecMul t F_id, ecMul t bg.P2)

/-- Waters IBE ciphertext for `M : GT` and randomness `s : ZMod r`:
    `(M + [s](e([a]P1, [b]P2)), [s]P2, [s]F_id)`. -/
def watersEnc (bg : Type3BilinearGroup r G1 G2 GT) (A1 : G1) (B2 : G2) (F_id : G1)
    (M : GT) (s : ZMod r) : GT × G2 × G1 :=
  (M + ecMul s (bg.e A1 B2), ecMul s bg.P2, ecMul s F_id)

/-- Waters IBE decryption: `C1 - e(d1, C2) + e(C3, d2)`. -/
def watersDec (bg : Type3BilinearGroup r G1 G2 GT) (d : G1 × G2) (ct : GT × G2 × G1) : GT :=
  ct.1 - bg.e d.1 ct.2.1 + bg.e ct.2.2 d.2

/-- **Waters IBE Decryption Completeness**. -/
theorem waters_ibe_decryption_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (a b t s : ZMod r) (F_id : G1) (hordF : r • F_id = 0) (M : GT) :
    watersDec bg (watersKeyGen bg a b F_id t)
      (watersEnc bg (ecMul a bg.P1) (ecMul b bg.P2) F_id M s) = M := by
  dsimp only [watersDec, watersKeyGen, watersEnc]
  rw [bg.e_add_left, e_ecMul_both bg (a * b) s, e_ecMul_left bg t F_id,
      e_ecMul_right bg s F_id, e_ecMul_left bg s F_id, e_ecMul_right bg t F_id]
  have hordEF : r • bg.e F_id bg.P2 = 0 := by
    rw [← e_nsmul_left bg r F_id bg.P2, hordF, e_zero_left]
  rw [← ecMul_mul (bg.e F_id bg.P2) hordEF t s, ← ecMul_mul (bg.e F_id bg.P2) hordEF s t,
      mul_comm t s]
  rw [e_ecMul_both bg a b, ← ecMul_mul (bg.e bg.P1 bg.P2) (e_order_T bg) s (a * b),
      mul_comm s (a * b)]
  abel

/-- **Waters IBE Additive Ciphertext Homomorphism**. -/
theorem waters_ibe_homomorphic_add (bg : Type3BilinearGroup r G1 G2 GT)
    (a b s1 s2 : ZMod r) (F_id : G1) (hordF : r • F_id = 0) (M1 M2 : GT) :
    let A1 := ecMul a bg.P1
    let B2 := ecMul b bg.P2
    let ct1 := watersEnc bg A1 B2 F_id M1 s1
    let ct2 := watersEnc bg A1 B2 F_id M2 s2
    (ct1.1 + ct2.1, ct1.2.1 + ct2.2.1, ct1.2.2 + ct2.2.2) =
      watersEnc bg A1 B2 F_id (M1 + M2) (s1 + s2) := by
  dsimp only [watersEnc]
  have hordAB : r • bg.e (ecMul a bg.P1) (ecMul b bg.P2) = 0 := by
    rw [e_ecMul_both bg a b]
    exact ecMul_order (bg.e bg.P1 bg.P2) (e_order_T bg) (a * b)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [ecMul_add _ hordAB s1 s2]; abel
  · rw [ecMul_add bg.P2 bg.hord2 s1 s2]
  · rw [ecMul_add F_id hordF s1 s2]

/-- **Keyless Ciphertext Re-Randomization Completeness**: adding a fresh encryption of `0`
    preserves decryption to `M`. -/
theorem waters_ibe_rerand_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (a b t s δ : ZMod r) (F_id : G1) (hordF : r • F_id = 0) (M : GT) :
    let A1 := ecMul a bg.P1
    let B2 := ecMul b bg.P2
    let ct := watersEnc bg A1 B2 F_id M s
    let zero_ct := watersEnc bg A1 B2 F_id 0 δ
    watersDec bg (watersKeyGen bg a b F_id t)
      (ct.1 + zero_ct.1, ct.2.1 + zero_ct.2.1, ct.2.2 + zero_ct.2.2) = M := by
  dsimp only
  rw [waters_ibe_homomorphic_add bg a b s δ F_id hordF M 0, add_zero]
  exact waters_ibe_decryption_completeness bg a b t (s + δ) F_id hordF M

/-- **Zero-ROM Abort-Free Key Simulation (No `[a * b]P1` Needed!)**:
    When `F_id = [J]B1 + [K]P1` with `J ≠ 0`, the simulator knowing ONLY `(A1 = [a]P1, A2 = [a]P2)`
    computes `d_sim = ([-(K * J⁻¹)]A1 + [t']F_id, [-J⁻¹]A2 + [t']P2)`, which equals the
    EXACT real private key `watersKeyGen bg a b F_id (t' - a * J⁻¹)`! -/
def watersSimKeyGen (bg : Type3BilinearGroup r G1 G2 GT)
    (A1 : G1) (A2 : G2) (F_id : G1) (J K t' : ZMod r) : G1 × G2 :=
  (ecMul (-(K * J⁻¹)) A1 + ecMul t' F_id, ecMul (-J⁻¹) A2 + ecMul t' bg.P2)

theorem waters_ibe_sim_keygen_eq_real (bg : Type3BilinearGroup r G1 G2 GT)
    (a b J K t' : ZMod r) (hJ : J ≠ 0) :
    let B1 := ecMul b bg.P1
    let F_id := ecMul J B1 + ecMul K bg.P1
    watersSimKeyGen bg (ecMul a bg.P1) (ecMul a bg.P2) F_id J K t' =
      watersKeyGen bg a b F_id (t' - a * J⁻¹) := by
  dsimp only [watersSimKeyGen, watersKeyGen]
  have hF : ecMul J (ecMul b bg.P1) + ecMul K bg.P1 = ecMul (J * b + K) bg.P1 := by
    rw [← ecMul_mul bg.P1 bg.hord1 J b, ← ecMul_add bg.P1 bg.hord1]
  apply Prod.ext
  · dsimp only
    rw [hF, ← ecMul_mul bg.P1 bg.hord1, ← ecMul_mul bg.P1 bg.hord1,
        ← ecMul_mul bg.P1 bg.hord1, ← ecMul_add bg.P1 bg.hord1, ← ecMul_add bg.P1 bg.hord1]
    congr 1
    field_simp [hJ]
    ring
  · dsimp only
    rw [← ecMul_mul bg.P2 bg.hord2, ← ecMul_add bg.P2 bg.hord2]
    congr 1
    ring

/-- Bijection `t' ↦ t' - a * J⁻¹` linking simulated and real Waters IBE keys. -/
def watersKeyShiftEquiv (a J : ZMod r) : ZMod r ≃ ZMod r where
  toFun := fun t' => t' - a * J⁻¹
  invFun := fun t => t + a * J⁻¹
  left_inv := fun t' => by ring
  right_inv := fun t => by ring

/-- Rational acceptance probability of distinguisher `D : (G1 × G2) → Prop` on real vs
    simulated Waters IBE keys over uniform randomness in `ZMod r`. -/
noncomputable def watersKeyProb (r : ℕ) [Fact r.Prime] (gen : ZMod r → G1 × G2)
    (D : G1 × G2 → Prop) : ℚ :=
  ((Finset.univ.filter (fun t : ZMod r => D (gen t))).card : ℚ) / (r : ℚ)

/-- **Exact Zero-TVD Key-Simulation Indistinguishability (`TVD = 0` in `ℚ`)**:
    Whenever `J ≠ 0`, the simulator's key distribution is IDENTICAL to real `watersKeyGen`. -/
theorem waters_ibe_sim_key_zero_tvd (bg : Type3BilinearGroup r G1 G2 GT)
    (a b J K : ZMod r) (hJ : J ≠ 0) (D : G1 × G2 → Prop) :
    let F_id := ecMul J (ecMul b bg.P1) + ecMul K bg.P1
    |watersKeyProb r (fun t' => watersSimKeyGen bg (ecMul a bg.P1) (ecMul a bg.P2) F_id J K t') D -
     watersKeyProb r (fun t => watersKeyGen bg a b F_id t) D| = 0 := by
  dsimp only [watersKeyProb]
  have hcard :
      (Finset.univ.filter (fun t' : ZMod r =>
        D (watersSimKeyGen bg (ecMul a bg.P1) (ecMul a bg.P2)
          (ecMul J (ecMul b bg.P1) + ecMul K bg.P1) J K t'))).card =
      (Finset.univ.filter (fun t : ZMod r =>
        D (watersKeyGen bg a b (ecMul J (ecMul b bg.P1) + ecMul K bg.P1) t))).card := by
    refine Finset.card_bij
      (fun t' _ => watersKeyShiftEquiv a J t')
      (fun t' ht' => ?_)
      (fun x1 _ x2 _ h => (watersKeyShiftEquiv a J).injective h)
      (fun t ht => ?_)
    · rw [Finset.mem_filter] at ht' ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [watersKeyShiftEquiv, Equiv.coe_fn_mk,
        ← waters_ibe_sim_keygen_eq_real bg a b J K t' hJ] using ht'.2
    · refine ⟨(watersKeyShiftEquiv a J).symm t, ?_, (watersKeyShiftEquiv a J).apply_symm_apply t⟩
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [waters_ibe_sim_keygen_eq_real bg a b J K ((watersKeyShiftEquiv a J).symm t) hJ]
      have harg : (watersKeyShiftEquiv a J).symm t - a * J⁻¹ = t := by
        simp [watersKeyShiftEquiv]
      rw [harg]
      exact ht.2
  rw [hcard, sub_self, abs_zero]

/-- **Constructive BDH Challenge Embedding (`J(id*) = 0`)**:
    On a real co-BDH challenge `(C1 = [c]P1, C2 = [c]P2, Z = [a*b*c]e(P1, P2))`,
    `(M + Z, C2, [K]C1)` is IDENTICALLY equal to `watersEnc` for `F(id*) = [K]P1` under `s = c`! -/
theorem waters_ibe_bdh_challenge_real_eq_enc (bg : Type3BilinearGroup r G1 G2 GT)
    (a b c K : ZMod r) (M : GT) :
    (M + ecMul (a * b * c) (bg.e bg.P1 bg.P2), ecMul c bg.P2, ecMul K (ecMul c bg.P1)) =
      watersEnc bg (ecMul a bg.P1) (ecMul b bg.P2) (ecMul K bg.P1) M c := by
  dsimp only [watersEnc]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · rw [e_ecMul_both bg a b, ← ecMul_mul (bg.e bg.P1 bg.P2) (e_order_T bg) c (a * b),
        mul_comm c (a * b)]
  · rw [← ecMul_mul bg.P1 bg.hord1 K c, ← ecMul_mul bg.P1 bg.hord1 c K, mul_comm K c]

/-- **Ideal OTP Zero-TVD Message Hiding in `GT`** (when challenge `Z = [z]e(P1, P2)` is uniform). -/
theorem waters_ibe_ideal_zero_tvd_hiding (bg : Type3BilinearGroup r G1 G2 GT)
    (m0 m1 : ZMod r) (D : GT → Prop) :
    let gT := bg.e bg.P1 bg.P2
    |((Finset.univ.filter (fun z : ZMod r => D (ecMul m0 gT + ecMul z gT))).card : ℚ) / (r : ℚ) -
     ((Finset.univ.filter (fun z : ZMod r => D (ecMul m1 gT + ecMul z gT))).card : ℚ) / (r : ℚ)| = 0 := by
  dsimp only
  let shift : ZMod r ≃ ZMod r :=
    { toFun := fun z => z + (m0 - m1)
      invFun := fun z => z - (m0 - m1)
      left_inv := fun z => by ring
      right_inv := fun z => by ring }
  have hcard :
      (Finset.univ.filter (fun z : ZMod r => D (ecMul m0 (bg.e bg.P1 bg.P2) + ecMul z (bg.e bg.P1 bg.P2)))).card =
      (Finset.univ.filter (fun z : ZMod r => D (ecMul m1 (bg.e bg.P1 bg.P2) + ecMul z (bg.e bg.P1 bg.P2)))).card := by
    refine Finset.card_bij
      (fun z _ => shift z)
      (fun z hz => ?_)
      (fun x1 _ x2 _ h => shift.injective h)
      (fun w hw => ?_)
    · rw [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : ecMul m1 (bg.e bg.P1 bg.P2) + ecMul (shift z) (bg.e bg.P1 bg.P2) =
          ecMul m0 (bg.e bg.P1 bg.P2) + ecMul z (bg.e bg.P1 bg.P2) := by
        rw [← ecMul_add _ (e_order_T bg), ← ecMul_add _ (e_order_T bg)]
        congr 1; simp only [shift, Equiv.coe_fn_mk]; ring
      rw [heq]; exact hz.2
    · refine ⟨shift.symm w, ?_, shift.apply_symm_apply w⟩
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : ecMul m0 (bg.e bg.P1 bg.P2) + ecMul (shift.symm w) (bg.e bg.P1 bg.P2) =
          ecMul m1 (bg.e bg.P1 bg.P2) + ecMul w (bg.e bg.P1 bg.P2) := by
        rw [← ecMul_add _ (e_order_T bg), ← ecMul_add _ (e_order_T bg)]
        congr 1; simp only [shift, Equiv.coe_fn_symm_mk]; ring
      rw [heq]; exact hw.2
  rw [hcard, sub_self, abs_zero]

end WatersIBE

-- ============================================================================
-- Section 4: Waters (EUROCRYPT 2005) Standard-Model Short Signatures
-- ============================================================================

section WatersSig

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Waters standard-model short signature pairing verification:
    `e(σ1, P2) = e(A1, B2) + e(F_m, σ2)`. -/
def watersSigVerify (bg : Type3BilinearGroup r G1 G2 GT)
    (A1 : G1) (B2 : G2) (F_m : G1) (sig : G1 × G2) : Prop :=
  bg.e sig.1 bg.P2 = bg.e A1 B2 + bg.e F_m sig.2

/-- **Waters Signature Verification Completeness**. -/
theorem waters_sig_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (a b t : ZMod r) (F_m : G1) :
    watersSigVerify bg (ecMul a bg.P1) (ecMul b bg.P2) F_m (watersKeyGen bg a b F_m t) := by
  dsimp only [watersSigVerify, watersKeyGen]
  rw [bg.e_add_left, e_ecMul_left bg (a * b) bg.P1 bg.P2, e_ecMul_both bg a b,
      e_ecMul_left bg t F_m bg.P2, e_ecMul_right bg t F_m bg.P2]

/-- **Waters Signature Non-Degeneracy Relation**:
    For `F_m = [f_m]P1`, a pair `([s1]P1, [s2]P2)` passes `watersSigVerify` iff
    `s1 = a * b + f_m * s2`. -/
theorem waters_sig_verify_iff_relation (bg : Type3BilinearGroup r G1 G2 GT)
    (a b f_m s1 s2 : ZMod r) :
    watersSigVerify bg (ecMul a bg.P1) (ecMul b bg.P2) (ecMul f_m bg.P1)
      (ecMul s1 bg.P1, ecMul s2 bg.P2) ↔ s1 = a * b + f_m * s2 := by
  dsimp only [watersSigVerify]
  rw [e_ecMul_left bg s1 bg.P1 bg.P2, e_ecMul_both bg a b, e_ecMul_both bg f_m s2,
      ← ecMul_add (bg.e bg.P1 bg.P2) (e_order_T bg)]
  constructor
  · exact e_target_injective bg s1 (a * b + f_m * s2)
  · intro h; rw [h]

/-- **Constructive Zero-ROM CDH Forgery Extraction (`J(m*) = 0`)**:
    When `F(m*) = [K]P1` (since `J(m*) = 0`), ANY valid forgery `(σ1 = [s1]P1, σ2 = [s2]P2)`
    satisfies `s1 - K * s2 = a * b`, directly extracting `[a * b]P1 = CDH([a]P1, [b]P1)`! -/
theorem waters_sig_forgery_scalar_cdh (bg : Type3BilinearGroup r G1 G2 GT)
    (a b K s1 s2 : ZMod r)
    (hver : watersSigVerify bg (ecMul a bg.P1) (ecMul b bg.P2) (ecMul K bg.P1)
      (ecMul s1 bg.P1, ecMul s2 bg.P2)) :
    ecMul (s1 - K * s2) bg.P1 = ecMul (a * b) bg.P1 := by
  have hrel := (waters_sig_verify_iff_relation bg a b K s1 s2).mp hver
  congr 1
  linear_combination hrel

/-- **Constructive Target-Group Forgery Extraction (No `G2 → G1` Map Required!)**:
    When `F(m*) = [K]P1`, ANY valid Type-III forgery `(σ1, σ2)` directly extracts
    `e(σ1, P2) - e(P1, [K]σ2) = [a * b]e(P1, P2)`. -/
theorem waters_sig_forgery_target_extract (bg : Type3BilinearGroup r G1 G2 GT)
    (a b K : ZMod r) (sig : G1 × G2)
    (hver : watersSigVerify bg (ecMul a bg.P1) (ecMul b bg.P2) (ecMul K bg.P1) sig) :
    bg.e sig.1 bg.P2 - bg.e bg.P1 (ecMul K sig.2) = ecMul (a * b) (bg.e bg.P1 bg.P2) := by
  dsimp only [watersSigVerify] at hver
  rw [hver, e_ecMul_both bg a b, e_ecMul_left bg K bg.P1 sig.2,
      e_ecMul_right bg K bg.P1 sig.2, add_sub_cancel_right]

/-- Public signature re-randomization `(σ1, σ2) ↦ (σ1 + [δ]F_m, σ2 + [δ]P2)`. -/
def watersSigRerand (bg : Type3BilinearGroup r G1 G2 GT) (F_m : G1)
    (sig : G1 × G2) (δ : ZMod r) : G1 × G2 :=
  (sig.1 + ecMul δ F_m, sig.2 + ecMul δ bg.P2)

theorem waters_sig_rerand_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (A1 : G1) (B2 : G2) (F_m : G1) (sig : G1 × G2) (δ : ZMod r)
    (hver : watersSigVerify bg A1 B2 F_m sig) :
    watersSigVerify bg A1 B2 F_m (watersSigRerand bg F_m sig δ) := by
  dsimp only [watersSigVerify, watersSigRerand] at *
  rw [bg.e_add_left, bg.e_add_right, hver, e_ecMul_left bg δ F_m bg.P2,
      e_ecMul_right bg δ F_m bg.P2]
  abel

/-- **Exact Zero-TVD Public Signature Re-Randomization Unlinkability (`TVD = 0` in `ℚ`)**:
    Re-randomizing any valid signature `(watersKeyGen bg a b F_m t0)` with uniform `δ ∈ ZMod r`
    is identically distributed to a fresh signature `watersKeyGen bg a b F_m t`! -/
theorem waters_sig_rerand_zero_tvd (bg : Type3BilinearGroup r G1 G2 GT)
    (a b t0 : ZMod r) (F_m : G1) (hordF : r • F_m = 0) (D : G1 × G2 → Prop) :
    |watersKeyProb r (fun δ => watersSigRerand bg F_m (watersKeyGen bg a b F_m t0) δ) D -
     watersKeyProb r (fun t => watersKeyGen bg a b F_m t) D| = 0 := by
  dsimp only [watersKeyProb]
  let shift : ZMod r ≃ ZMod r :=
    { toFun := fun δ => t0 + δ
      invFun := fun t => t - t0
      left_inv := fun δ => by ring
      right_inv := fun t => by ring }
  have hrerand_eq : ∀ δ : ZMod r,
      watersSigRerand bg F_m (watersKeyGen bg a b F_m t0) δ =
        watersKeyGen bg a b F_m (shift δ) := by
    intro δ
    simp only [watersSigRerand, watersKeyGen, shift, Equiv.coe_fn_mk]
    refine Prod.ext ?_ ?_
    · rw [add_assoc, ← ecMul_add F_m hordF t0 δ]
    · rw [← ecMul_add bg.P2 bg.hord2 t0 δ]
  have hcard :
      (Finset.univ.filter (fun δ : ZMod r =>
        D (watersSigRerand bg F_m (watersKeyGen bg a b F_m t0) δ))).card =
      (Finset.univ.filter (fun t : ZMod r =>
        D (watersKeyGen bg a b F_m t))).card := by
    refine Finset.card_bij
      (fun δ _ => shift δ)
      (fun δ hδ => ?_)
      (fun x1 _ x2 _ h => shift.injective h)
      (fun t ht => ?_)
    · rw [Finset.mem_filter] at hδ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hrerand_eq δ]; exact hδ.2
    · refine ⟨shift.symm t, ?_, shift.apply_symm_apply t⟩
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hrerand_eq (shift.symm t), shift.apply_symm_apply t]; exact ht.2
  rw [hcard, sub_self, abs_zero]

end WatersSig

end WatersStandardModel
