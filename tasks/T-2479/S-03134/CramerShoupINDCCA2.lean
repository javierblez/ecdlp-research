import Mathlib

/-!
# T-2479: Cramer-Shoup (CRYPTO 1998) IND-CCA2 Public-Key Cryptosystem in Lean 4
# Projective Hash Proof System, Conditional <= q_D/r Invalid-Ciphertext Rejection,
# Exact Zero-TVD Non-DH Message Hiding, and Finite IND-CCA2 -> DDH Reduction

Standalone Lean 4 + Mathlib formalization over any prime-order elliptic-curve group
`[AddCommGroup G]` with generator `P : G` satisfying `r • P = 0` and `P ≠ 0` (prime `r`),
and second base `g2 = [w]P` (`w ≠ 0`):

1. **Prime-Order Group Core**: `ZMod r` scalar multiplication `ecMul`, algebraic laws,
   point-addition linearity, trivial kernel (`ecMul_eq_zero_iff`), and injectivity (`ecMul_injective`).
2. **Cramer-Shoup Scheme, Projective Hash Proof Invariance & Completeness**:
   - 6-scalar secret key `(x1, x2, y1, y2, z1, z2)`, public key `(c, d, h)`, ciphertext `(u1, u2, e, v)`,
   - Projective hash mask invariance (`cs_proj_mask_invariance`) and tag invariance (`cs_proj_tag_invariance`)
     on valid DH tuples `([k]P, [k]g2)`,
   - Tag completeness (`cs_tag_completeness`), payload completeness (`cs_payload_completeness`),
     and full decryption completeness (`cs_decrypt_completeness`).
3. **Exact `r^3` Secret-Key Fiber `Equiv` & Closed-Form Non-DH Tag/Mask Formulas**:
   - Exact characterization of keys matching `([ac]P, [ad]P, [az]P)` (`csKeyGen_eq_iff`),
   - Explicit bijection `csFiberEquiv : (ZMod r × ZMod r × ZMod r) ≃ CSFiber P w ac ad az` and
     cardinality `Fintype.card (CSFiber P w ac ad az) = r ^ 3` (`csFiber_card`),
   - Closed-form non-DH mask (`cs_nonDH_mask_formula`) and tag (`cs_nonDH_tag_formula`) identities.
4. **Unconditional Invalid-Ciphertext Rejection & `q_D`-Query Bound**:
   - Unconditional acceptance count `≤ r^2` (`cs_uncond_accept_card_le`) and probability `≤ 1/r`
     (`cs_uncond_accept_prob_le`), with exact `= r^2` and `= 1/r` on `<P>`
     (`cs_uncond_accept_card_eq_on_subgroup`, `cs_uncond_accept_prob_eq_on_subgroup`),
   - Unconditional `q_D`-query union bound `≤ q_D/r` (`cs_uncond_qD_union_bound`).
5. **2×2 Vandermonde Pairwise Independence & Conditional CCA2 Rejection**:
   - Explicit bijection `vandermondeEquiv` `(x2, y2) ↦ (x2 + α1*y2, x2 + α2*y2)` for `α1 ≠ α2`,
   - Exact `r^2` conditional fiber given public key AND non-DH challenge tag `v*` at `α*`
     (`csCondFiberEquiv`, `csCondFiber_card`),
   - Conditional acceptance count `≤ r` / probability `≤ 1/r` (and exact `= 1/r` on `<P>`) for ANY
     invalid non-DH query with `α ≠ α*` (`cs_cond_query_card_le`, `cs_cond_query_prob_le`,
     `cs_cond_query_prob_eq_on_subgroup`),
   - Conditional `q_D`-query union bound `≤ q_D/r` (`cs_cond_qD_union_bound`).
6. **Exact Zero-TVD Non-DH Message Hiding & Finite IND-CCA2 → DDH Bound**:
   - Explicit `z2` shift bijection (`cs_nonDH_z2_shift_equiv`), exact zero-TVD hiding over `z2`
     (`cs_nonDH_zero_tvd_message_hiding`) and over the full `r^2` conditional fiber
     (`cs_cond_fiber_zero_tvd_message_hiding`),
   - Exact `1/2` ideal guessing probability (`cs_nonDH_ideal_guess_prob_half`),
   - Finite IND-CCA2 → DDH game-hopping bound `|p_real - 1/2| ≤ adv_DDH + q_D/r`
     (`cs_ind_cca2_ddh_bound` and end-to-end concrete `cs_ind_cca2_concrete_ddh_bound`).

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace CramerShoupINDCCA2

open Finset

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

omit [Fact r.Prime] in
theorem ecMul_add_point (a : ZMod r) (Q R : G) :
    ecMul a (Q + R) = ecMul a Q + ecMul a R := by
  simp only [ecMul, smul_add]

omit [Fact r.Prime] in
theorem ecMul_order (P : G) (hord : r • P = 0) (a : ZMod r) :
    r • ecMul a P = 0 := by
  simp only [ecMul]
  rw [← mul_nsmul, mul_comm a.val r, mul_nsmul, hord, nsmul_zero]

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
-- Section 2: Cramer-Shoup Scheme, Projective Hash Invariance & Completeness
-- ============================================================================

section CramerShoupScheme

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Cramer-Shoup 6-scalar secret key `(x1, x2, y1, y2, z1, z2) ∈ (ZMod r)^6`. -/
@[ext]
structure CSSecretKey (r : ℕ) where
  x1 : ZMod r
  x2 : ZMod r
  y1 : ZMod r
  y2 : ZMod r
  z1 : ZMod r
  z2 : ZMod r
  deriving DecidableEq

/-- Cramer-Shoup 3-point public key `(c, d, h) ∈ G^3`. -/
@[ext]
structure CSPubKey (G : Type*) where
  c : G
  d : G
  h : G
  deriving DecidableEq

/-- Cramer-Shoup 4-point ciphertext `(u1, u2, e, v) ∈ G^4`. -/
@[ext]
structure CSCiphertext (G : Type*) where
  u1 : G
  u2 : G
  e : G
  v : G
  deriving DecidableEq

/-- Public key generation `c = [x1]g1 + [x2]g2`, `d = [y1]g1 + [y2]g2`, `h = [z1]g1 + [z2]g2`. -/
def csKeyGen (g1 g2 : G) (sk : CSSecretKey r) : CSPubKey G :=
  ⟨ecMul sk.x1 g1 + ecMul sk.x2 g2,
   ecMul sk.y1 g1 + ecMul sk.y2 g2,
   ecMul sk.z1 g1 + ecMul sk.z2 g2⟩

/-- Secret-key projective hash mask `Λ_z(u1, u2) = [z1]u1 + [z2]u2`. -/
def csMask (sk : CSSecretKey r) (u1 u2 : G) : G :=
  ecMul sk.z1 u1 + ecMul sk.z2 u2

/-- Secret-key projective hash tag `Λ_{x,y}(u1, u2, α) = [x1 + α*y1]u1 + [x2 + α*y2]u2`. -/
def csTag (sk : CSSecretKey r) (u1 u2 : G) (α : ZMod r) : G :=
  ecMul (sk.x1 + α * sk.y1) u1 + ecMul (sk.x2 + α * sk.y2) u2

/-- Cramer-Shoup encryption with randomness `k : ZMod r`, message `m : G`, and hash `H`. -/
def csEncrypt (g1 g2 : G) (pk : CSPubKey G) (H : G → G → G → ZMod r)
    (k : ZMod r) (m : G) : CSCiphertext G :=
  let u1 := ecMul k g1
  let u2 := ecMul k g2
  let e := m + ecMul k pk.h
  let α := H u1 u2 e
  let v := ecMul k pk.c + ecMul (k * α) pk.d
  ⟨u1, u2, e, v⟩

/-- Payload recovery `e - Λ_z(u1, u2)`. -/
def csDecryptPayload (sk : CSSecretKey r) (ct : CSCiphertext G) : G :=
  ct.e - csMask sk ct.u1 ct.u2

/-- Full Cramer-Shoup decryption with projective hash tag verification. -/
def csDecrypt [DecidableEq G] (sk : CSSecretKey r) (H : G → G → G → ZMod r)
    (ct : CSCiphertext G) : Option G :=
  if csTag sk ct.u1 ct.u2 (H ct.u1 ct.u2 ct.e) = ct.v then
    some (csDecryptPayload sk ct)
  else
    none

/-- **Public-Key Scalar Representation**: for `g2 = [w]P`, `(c, d, h)` equals
    `([x1 + w*x2]P, [y1 + w*y2]P, [z1 + w*z2]P)`. -/
theorem cs_pk_scalars (P : G) (hordP : r • P = 0) (w : ZMod r) (sk : CSSecretKey r) :
    csKeyGen P (ecMul w P) sk =
    ⟨ecMul (sk.x1 + w * sk.x2) P,
     ecMul (sk.y1 + w * sk.y2) P,
     ecMul (sk.z1 + w * sk.z2) P⟩ := by
  unfold csKeyGen
  congr 1
  · rw [← ecMul_mul P hordP sk.x2 w, mul_comm sk.x2 w, ← ecMul_add P hordP]
  · rw [← ecMul_mul P hordP sk.y2 w, mul_comm sk.y2 w, ← ecMul_add P hordP]
  · rw [← ecMul_mul P hordP sk.z2 w, mul_comm sk.z2 w, ← ecMul_add P hordP]

/-- **Projective Hash Mask Invariance on Valid DH Tuples**:
    On any valid DH tuple `([k]g1, [k]g2)`, `csMask sk ([k]g1) ([k]g2) = [k](pk.h)`. -/
theorem cs_proj_mask_invariance (g1 g2 : G) (hord1 : r • g1 = 0) (hord2 : r • g2 = 0)
    (sk : CSSecretKey r) (k : ZMod r) :
    csMask sk (ecMul k g1) (ecMul k g2) = ecMul k (csKeyGen g1 g2 sk).h := by
  unfold csMask csKeyGen
  dsimp only
  rw [ecMul_add_point]
  rw [← ecMul_mul g1 hord1 sk.z1 k, ← ecMul_mul g1 hord1 k sk.z1, mul_comm sk.z1 k]
  rw [← ecMul_mul g2 hord2 sk.z2 k, ← ecMul_mul g2 hord2 k sk.z2, mul_comm sk.z2 k]

/-- **Projective Hash Tag Invariance on Valid DH Tuples**:
    On any valid DH tuple `([k]g1, [k]g2)` and any `α : ZMod r`,
    `csTag sk ([k]g1) ([k]g2) α = [k](pk.c) + [k*α](pk.d)`. -/
theorem cs_proj_tag_invariance (g1 g2 : G) (hord1 : r • g1 = 0) (hord2 : r • g2 = 0)
    (sk : CSSecretKey r) (k α : ZMod r) :
    csTag sk (ecMul k g1) (ecMul k g2) α =
    ecMul k (csKeyGen g1 g2 sk).c + ecMul (k * α) (csKeyGen g1 g2 sk).d := by
  unfold csTag csKeyGen
  dsimp only
  rw [ecMul_add_point, ecMul_add_point]
  rw [← ecMul_mul g1 hord1 (sk.x1 + α * sk.y1) k,
      ← ecMul_mul g2 hord2 (sk.x2 + α * sk.y2) k,
      ← ecMul_mul g1 hord1 k sk.x1, ← ecMul_mul g2 hord2 k sk.x2,
      ← ecMul_mul g1 hord1 (k * α) sk.y1, ← ecMul_mul g2 hord2 (k * α) sk.y2]
  have h1 : (sk.x1 + α * sk.y1) * k = k * sk.x1 + k * α * sk.y1 := by ring
  have h2 : (sk.x2 + α * sk.y2) * k = k * sk.x2 + k * α * sk.y2 := by ring
  rw [h1, h2, ecMul_add g1 hord1, ecMul_add g2 hord2]
  abel

/-- **Cramer-Shoup Tag Completeness**: every honest ciphertext passes the decryption tag check. -/
theorem cs_tag_completeness (g1 g2 : G) (hord1 : r • g1 = 0) (hord2 : r • g2 = 0)
    (sk : CSSecretKey r) (H : G → G → G → ZMod r) (k : ZMod r) (m : G) :
    let ct := csEncrypt g1 g2 (csKeyGen g1 g2 sk) H k m
    csTag sk ct.u1 ct.u2 (H ct.u1 ct.u2 ct.e) = ct.v := by
  unfold csEncrypt
  dsimp only
  exact cs_proj_tag_invariance g1 g2 hord1 hord2 sk k _

/-- **Cramer-Shoup Payload Completeness**: payload decryption recovers `m` exactly. -/
theorem cs_payload_completeness (g1 g2 : G) (hord1 : r • g1 = 0) (hord2 : r • g2 = 0)
    (sk : CSSecretKey r) (H : G → G → G → ZMod r) (k : ZMod r) (m : G) :
    csDecryptPayload sk (csEncrypt g1 g2 (csKeyGen g1 g2 sk) H k m) = m := by
  unfold csDecryptPayload csEncrypt
  dsimp only
  rw [cs_proj_mask_invariance g1 g2 hord1 hord2 sk k, add_sub_cancel_right]

/-- **Cramer-Shoup Full Decryption Completeness**: `csDecrypt` returns `some m` on every
    honestly encrypted ciphertext. -/
theorem cs_decrypt_completeness [DecidableEq G] (g1 g2 : G) (hord1 : r • g1 = 0) (hord2 : r • g2 = 0)
    (sk : CSSecretKey r) (H : G → G → G → ZMod r) (k : ZMod r) (m : G) :
    csDecrypt sk H (csEncrypt g1 g2 (csKeyGen g1 g2 sk) H k m) = some m := by
  unfold csDecrypt
  have htag := cs_tag_completeness g1 g2 hord1 hord2 sk H k m
  have hpay := cs_payload_completeness g1 g2 hord1 hord2 sk H k m
  rw [if_pos htag, hpay]

end CramerShoupScheme

-- ============================================================================
-- Section 3: Exact r^3 Secret-Key Fiber Equiv & Non-DH Closed-Form Formulas
-- ============================================================================

section SecretKeyFiber

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- The secret-key fiber matching fixed public key `([ac]P, [ad]P, [az]P)` for `g2 = [w]P`. -/
def CSFiber (P : G) (w ac ad az : ZMod r) : Type _ :=
  { sk : CSSecretKey r //
      csKeyGen P (ecMul w P) sk = ⟨ecMul ac P, ecMul ad P, ecMul az P⟩ }

/-- Explicit 3-parameter fiber key determined by `(x2, y2, z2) ∈ (ZMod r)^3`. -/
def fiberKey (w ac ad az : ZMod r) (t : ZMod r × ZMod r × ZMod r) : CSSecretKey r :=
  ⟨ac - w * t.1, t.1, ad - w * t.2.1, t.2.1, az - w * t.2.2, t.2.2⟩

/-- Exact scalar equations characterizing membership in `CSFiber P w ac ad az`. -/
theorem csKeyGen_eq_iff (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az : ZMod r) (sk : CSSecretKey r) :
    csKeyGen P (ecMul w P) sk = ⟨ecMul ac P, ecMul ad P, ecMul az P⟩ ↔
    sk.x1 + w * sk.x2 = ac ∧ sk.y1 + w * sk.y2 = ad ∧ sk.z1 + w * sk.z2 = az := by
  rw [cs_pk_scalars P hordP w sk]
  have hinj := ecMul_injective P hordP hP
  constructor
  · intro heq
    have hc : ecMul (sk.x1 + w * sk.x2) P = ecMul ac P := congrArg CSPubKey.c heq
    have hd : ecMul (sk.y1 + w * sk.y2) P = ecMul ad P := congrArg CSPubKey.d heq
    have hh : ecMul (sk.z1 + w * sk.z2) P = ecMul az P := congrArg CSPubKey.h heq
    exact ⟨hinj hc, hinj hd, hinj hh⟩
  · rintro ⟨hx, hy, hz⟩
    rw [hx, hy, hz]

/-- Every `fiberKey` lies in `CSFiber P w ac ad az`. -/
theorem fiberKey_mem (P : G) (hordP : r • P = 0) (w ac ad az : ZMod r)
    (t : ZMod r × ZMod r × ZMod r) :
    csKeyGen P (ecMul w P) (fiberKey w ac ad az t) = ⟨ecMul ac P, ecMul ad P, ecMul az P⟩ := by
  rw [cs_pk_scalars P hordP w (fiberKey w ac ad az t)]
  unfold fiberKey
  dsimp only
  have hx : ac - w * t.1 + w * t.1 = ac := by ring
  have hy : ad - w * t.2.1 + w * t.2.1 = ad := by ring
  have hz : az - w * t.2.2 + w * t.2.2 = az := by ring
  rw [hx, hy, hz]

/-- **Exact `r^3`-Element Secret-Key Fiber Bijection**:
    `(ZMod r × ZMod r × ZMod r) ≃ CSFiber P w ac ad az`. -/
def csFiberEquiv (P : G) (hordP : r • P = 0) (hP : P ≠ 0) (w ac ad az : ZMod r) :
    (ZMod r × ZMod r × ZMod r) ≃ CSFiber P w ac ad az where
  toFun t := ⟨fiberKey w ac ad az t, fiberKey_mem P hordP w ac ad az t⟩
  invFun s := (s.1.x2, s.1.y2, s.1.z2)
  left_inv t := by
    rcases t with ⟨x2, y2, z2⟩
    rfl
  right_inv s := by
    rcases s with ⟨sk, hsk⟩
    have ⟨hx, hy, hz⟩ := (csKeyGen_eq_iff P hordP hP w ac ad az sk).mp hsk
    apply Subtype.ext
    unfold fiberKey
    dsimp only
    ext
    · linear_combination -hx
    · rfl
    · linear_combination -hy
    · rfl
    · linear_combination -hz
    · rfl

/-- **Exact Fiber Cardinality**: `|CSFiber P w ac ad az| = r^3`. -/
theorem csFiber_card (P : G) (hordP : r • P = 0) (hP : P ≠ 0) (w ac ad az : ZMod r)
    [Fintype (CSFiber P w ac ad az)] :
    Fintype.card (CSFiber P w ac ad az) = r ^ 3 := by
  rw [← Fintype.card_congr (csFiberEquiv P hordP hP w ac ad az)]
  simp only [Fintype.card_prod, ZMod.card]
  ring

/-- **Closed-Form Non-DH Mask Formula**:
    For `u1 = [r1]P`, `u2 = [r2]([w]P)` and any fiber key `fiberKey w ac ad az (x2, y2, z2)`,
    `csMask = [r1 * az + (r2 - r1) * w * z2]P`. -/
theorem cs_nonDH_mask_formula (P : G) (hordP : r • P = 0) (w ac ad az r1 r2 : ZMod r)
    (t : ZMod r × ZMod r × ZMod r) :
    csMask (fiberKey w ac ad az t) (ecMul r1 P) (ecMul r2 (ecMul w P)) =
    ecMul (r1 * az + (r2 - r1) * w * t.2.2) P := by
  unfold csMask fiberKey
  dsimp only
  rw [← ecMul_mul P hordP (az - w * t.2.2) r1,
      ← ecMul_mul P hordP r2 w,
      ← ecMul_mul P hordP t.2.2 (r2 * w),
      ← ecMul_add P hordP]
  congr 1
  ring

/-- **Closed-Form Non-DH Tag Formula**:
    For `u1 = [r1]P`, `u2 = [r2]([w]P)`, hash `α : ZMod r`, and any fiber key
    `fiberKey w ac ad az (x2, y2, z2)`,
    `csTag = [r1 * (ac + α * ad) + (r2 - r1) * w * (x2 + α * y2)]P`. -/
theorem cs_nonDH_tag_formula (P : G) (hordP : r • P = 0) (w ac ad az r1 r2 α : ZMod r)
    (t : ZMod r × ZMod r × ZMod r) :
    csTag (fiberKey w ac ad az t) (ecMul r1 P) (ecMul r2 (ecMul w P)) α =
    ecMul (r1 * (ac + α * ad) + (r2 - r1) * w * (t.1 + α * t.2.1)) P := by
  unfold csTag fiberKey
  dsimp only
  rw [← ecMul_mul P hordP ((ac - w * t.1) + α * (ad - w * t.2.1)) r1,
      ← ecMul_mul P hordP r2 w,
      ← ecMul_mul P hordP (t.1 + α * t.2.1) (r2 * w),
      ← ecMul_add P hordP]
  congr 1
  ring

end SecretKeyFiber

-- ============================================================================
-- Section 4: Unconditional Invalid-Ciphertext Rejection (<= 1/r and <= q_D/r)
-- ============================================================================

section UnconditionalRejection

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Unconditional acceptance predicate over the `r^3` fiber parameter space `(x2, y2, z2)`. -/
abbrev acceptsQuery (P : G) (w ac ad az r1 r2 α : ZMod r) (v : G)
    (t : ZMod r × ZMod r × ZMod r) : Prop :=
  csTag (fiberKey w ac ad az t) (ecMul r1 P) (ecMul r2 (ecMul w P)) α = v

/-- Helper: on a non-DH tuple (`r1 ≠ r2`, `w ≠ 0`), `(r2 - r1) * w ≠ 0`. -/
theorem nonDH_delta_ne_zero {w r1 r2 : ZMod r} (hw : w ≠ 0) (hndh : r1 ≠ r2) :
    (r2 - r1) * w ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr hndh.symm) hw

/-- **Unique `x2` Given `(y2, z2)` for Any Non-DH Ciphertext**:
    If two fiber keys with the same `(y2, z2)` both accept `(u1, u2, α, v)`, their `x2` match. -/
theorem cs_uncond_tag_unique_x2 (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1 r2 α : ZMod r) (v : G)
    (hw : w ≠ 0) (hndh : r1 ≠ r2) (x2 x2' y2 z2 : ZMod r)
    (h1 : acceptsQuery P w ac ad az r1 r2 α v (x2, y2, z2))
    (h2 : acceptsQuery P w ac ad az r1 r2 α v (x2', y2, z2)) :
    x2 = x2' := by
  unfold acceptsQuery at h1 h2
  rw [cs_nonDH_tag_formula P hordP] at h1 h2
  have hlin := ecMul_injective P hordP hP (h1.trans h2.symm)
  dsimp only at hlin
  have hΔ : (r2 - r1) * w ≠ 0 := nonDH_delta_ne_zero hw hndh
  have hmul : (r2 - r1) * w * (x2 - x2') = 0 := by linear_combination hlin
  have hdiff : x2 - x2' = 0 := (mul_eq_zero.mp hmul).resolve_left hΔ
  exact sub_eq_zero.mp hdiff

/-- **Unconditional Invalid-Ciphertext Acceptance Count `≤ r^2`**:
    At most `r^2` of the `r^3` fiber keys accept any non-DH ciphertext. -/
theorem cs_uncond_accept_card_le (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1 r2 α : ZMod r) (v : G)
    (hw : w ≠ 0) (hndh : r1 ≠ r2) :
    (Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
      acceptsQuery P w ac ad az r1 r2 α v t)).card ≤ r ^ 2 := by
  have hinj : Set.InjOn (fun t : ZMod r × ZMod r × ZMod r => t.2)
      ↑(Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
        acceptsQuery P w ac ad az r1 r2 α v t)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases a with ⟨ax, ay, az'⟩
    rcases b with ⟨bx, by', bz'⟩
    dsimp only at hab
    have hpy : ay = by' := congrArg Prod.fst hab
    have hpz : az' = bz' := congrArg Prod.snd hab
    subst hpy; subst hpz
    have hx := cs_uncond_tag_unique_x2 P hordP hP w ac ad az r1 r2 α v hw hndh ax bx ay az' ha hb
    subst hx; rfl
  calc (Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
          acceptsQuery P w ac ad az r1 r2 α v t)).card
      = ((Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
          acceptsQuery P w ac ad az r1 r2 α v t)).image (fun t => t.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (ZMod r × ZMod r)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = r ^ 2 := by simp [Fintype.card_prod, ZMod.card, sq]

/-- **Unconditional Invalid-Ciphertext Acceptance Probability `≤ 1/r`**. -/
theorem cs_uncond_accept_prob_le (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1 r2 α : ZMod r) (v : G)
    (hw : w ≠ 0) (hndh : r1 ≠ r2) :
    ((Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
      acceptsQuery P w ac ad az r1 r2 α v t)).card : ℚ) / ((r : ℚ) ^ 3) ≤
    1 / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hle : ((Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
      acceptsQuery P w ac ad az r1 r2 α v t)).card : ℚ) ≤ (r : ℚ) ^ 2 := by
    exact_mod_cast cs_uncond_accept_card_le P hordP hP w ac ad az r1 r2 α v hw hndh
  calc ((Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
          acceptsQuery P w ac ad az r1 r2 α v t)).card : ℚ) / ((r : ℚ) ^ 3)
      ≤ ((r : ℚ) ^ 2) / ((r : ℚ) ^ 3) := div_le_div_of_nonneg_right hle (by positivity)
    _ = 1 / (r : ℚ) := by field_simp [ne_of_gt hr_pos]

/-- **Exact Acceptance Count `= r^2` on `<P>`**:
    When `v = [tv]P ∈ <P>`, EXACTLY `r^2` of the `r^3` fiber keys accept. -/
theorem cs_uncond_accept_card_eq_on_subgroup (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1 r2 α tv : ZMod r) (hw : w ≠ 0) (hndh : r1 ≠ r2) :
    (Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
      acceptsQuery P w ac ad az r1 r2 α (ecMul tv P) t)).card = r ^ 2 := by
  have hΔ : (r2 - r1) * w ≠ 0 := nonDH_delta_ne_zero hw hndh
  let s0 : ZMod r := (tv - r1 * (ac + α * ad)) * ((r2 - r1) * w)⁻¹
  have hcard :
      (Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
        acceptsQuery P w ac ad az r1 r2 α (ecMul tv P) t)).card =
      (Finset.univ : Finset (ZMod r × ZMod r)).card := by
    refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases a with ⟨ax, ay, az'⟩; rcases b with ⟨bx, by', bz'⟩
      dsimp only at hab
      have hpy : ay = by' := congrArg Prod.fst hab
      have hpz : az' = bz' := congrArg Prod.snd hab
      subst hpy; subst hpz
      have hx := cs_uncond_tag_unique_x2 P hordP hP w ac ad az r1 r2 α (ecMul tv P) hw hndh
        ax bx ay az' ha hb
      subst hx; rfl
    · intro p _
      rcases p with ⟨y2, z2⟩
      refine ⟨(s0 - α * y2, y2, z2), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold acceptsQuery
      rw [cs_nonDH_tag_formula P hordP]
      dsimp only
      congr 1
      have hlin : (r2 - r1) * w * (s0 - α * y2 + α * y2) = tv - r1 * (ac + α * ad) := by
        have h1 : s0 - α * y2 + α * y2 = s0 := by ring
        rw [h1]
        dsimp only [s0]
        rw [mul_comm ((r2 - r1) * w), mul_assoc, inv_mul_cancel₀ hΔ, mul_one]
      linear_combination hlin
  rw [hcard]
  simp [Fintype.card_prod, ZMod.card, sq]

/-- **Exact Acceptance Probability `= 1/r` on `<P>`**. -/
theorem cs_uncond_accept_prob_eq_on_subgroup (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1 r2 α tv : ZMod r) (hw : w ≠ 0) (hndh : r1 ≠ r2) :
    ((Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
      acceptsQuery P w ac ad az r1 r2 α (ecMul tv P) t)).card : ℚ) / ((r : ℚ) ^ 3) =
    1 / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  rw [cs_uncond_accept_card_eq_on_subgroup P hordP hP w ac ad az r1 r2 α tv hw hndh]
  push_cast
  field_simp [ne_of_gt hr_pos]

/-- **Unconditional `q_D`-Query Invalid-Ciphertext Union Bound (`≤ q_D/r`)**:
    For ANY `q_D` invalid non-DH decryption queries, the probability over the `r^3` fiber that
    at least one query is accepted is at most `q_D / r`. -/
theorem cs_uncond_qD_union_bound (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az : ZMod r) (hw : w ≠ 0) (q_D : ℕ)
    (r1s r2s αs : Fin q_D → ZMod r) (vs : Fin q_D → G)
    (hndh : ∀ j : Fin q_D, r1s j ≠ r2s j) :
    ((Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
      ∃ j : Fin q_D, acceptsQuery P w ac ad az (r1s j) (r2s j) (αs j) (vs j) t)).card : ℚ) /
      ((r : ℚ) ^ 3) ≤
    (q_D : ℚ) / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hsub :
      Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
        ∃ j : Fin q_D, acceptsQuery P w ac ad az (r1s j) (r2s j) (αs j) (vs j) t) ⊆
      Finset.univ.biUnion (fun j : Fin q_D =>
        Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
          acceptsQuery P w ac ad az (r1s j) (r2s j) (αs j) (vs j) t)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hcard :
      (Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
        ∃ j : Fin q_D, acceptsQuery P w ac ad az (r1s j) (r2s j) (αs j) (vs j) t)).card ≤
      q_D * r ^ 2 := by
    calc (Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
            ∃ j : Fin q_D, acceptsQuery P w ac ad az (r1s j) (r2s j) (αs j) (vs j) t)).card
        ≤ (Finset.univ.biUnion (fun j : Fin q_D =>
            Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
              acceptsQuery P w ac ad az (r1s j) (r2s j) (αs j) (vs j) t))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j : Fin q_D, (Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
            acceptsQuery P w ac ad az (r1s j) (r2s j) (αs j) (vs j) t)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin q_D, r ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          exact cs_uncond_accept_card_le P hordP hP w ac ad az (r1s j) (r2s j) (αs j) (vs j)
            hw (hndh j)
      _ = q_D * r ^ 2 := by simp
  have hq : ((Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
      ∃ j : Fin q_D, acceptsQuery P w ac ad az (r1s j) (r2s j) (αs j) (vs j) t)).card : ℚ) ≤
      (q_D : ℚ) * (r : ℚ) ^ 2 := by
    exact_mod_cast hcard
  calc ((Finset.univ.filter (fun t : ZMod r × ZMod r × ZMod r =>
          ∃ j : Fin q_D, acceptsQuery P w ac ad az (r1s j) (r2s j) (αs j) (vs j) t)).card : ℚ) /
          ((r : ℚ) ^ 3)
      ≤ ((q_D : ℚ) * (r : ℚ) ^ 2) / ((r : ℚ) ^ 3) := div_le_div_of_nonneg_right hq (by positivity)
    _ = (q_D : ℚ) / (r : ℚ) := by field_simp [ne_of_gt hr_pos]

end UnconditionalRejection

-- ============================================================================
-- Section 5: 2x2 Vandermonde Pairwise Independence & Conditional CCA2 Bounds
-- ============================================================================

section ConditionalCCA2

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **2×2 Vandermonde Pairwise-Independence Bijection**:
    For ANY distinct hashes `α1 ≠ α2` in `ZMod r`, the linear evaluation map
    `(x2, y2) ↦ (x2 + α1 * y2, x2 + α2 * y2)` is an explicit bijection on `ZMod r × ZMod r`! -/
def vandermondeEquiv (α1 α2 : ZMod r) (hne : α1 ≠ α2) :
    (ZMod r × ZMod r) ≃ (ZMod r × ZMod r) where
  toFun p := (p.1 + α1 * p.2, p.1 + α2 * p.2)
  invFun s :=
    let y := (s.2 - s.1) * (α2 - α1)⁻¹
    (s.1 - α1 * y, y)
  left_inv p := by
    rcases p with ⟨x, y⟩
    have hdiff : α2 - α1 ≠ 0 := sub_ne_zero.mpr hne.symm
    have hy : ((x + α2 * y) - (x + α1 * y)) * (α2 - α1)⁻¹ = y := by
      have h1 : (x + α2 * y) - (x + α1 * y) = y * (α2 - α1) := by ring
      rw [h1, mul_assoc, mul_inv_cancel₀ hdiff, mul_one]
    dsimp only
    rw [hy]
    ext <;> ring
  right_inv s := by
    rcases s with ⟨s1, s2⟩
    have hdiff : α2 - α1 ≠ 0 := sub_ne_zero.mpr hne.symm
    dsimp only
    ext
    · ring
    · have h2 : s1 - α1 * ((s2 - s1) * (α2 - α1)⁻¹) + α2 * ((s2 - s1) * (α2 - α1)⁻¹) =
          s1 + (s2 - s1) * ((α2 - α1) * (α2 - α1)⁻¹) := by ring
      rw [h2, mul_inv_cancel₀ hdiff, mul_one]
      ring

/-- Target linear combination `s* = x2 + α* * y2` forced by non-DH challenge tag `v* = [tv*]P`. -/
def targetLinComb (w ac ad r1 r2 α tv : ZMod r) : ZMod r :=
  (tv - r1 * (ac + α * ad)) * ((r2 - r1) * w)⁻¹

/-- Parameterized conditional fiber key `(y2, z2) ↦ fiberKey (s* - α* * y2, y2, z2)` matching
    BOTH the public key `([ac]P, [ad]P, [az]P)` AND the non-DH challenge tag `v* = [tv*]P`. -/
def condFiberKey (w ac ad az r1s r2s αs tvs : ZMod r) (p : ZMod r × ZMod r) : CSSecretKey r :=
  let sstar := targetLinComb w ac ad r1s r2s αs tvs
  fiberKey w ac ad az (sstar - αs * p.1, p.1, p.2)

/-- Subtype of fiber parameters `(x2, y2, z2)` conditioned on non-DH challenge tag `v* = [tv*]P`. -/
def CSCondFiber (P : G) (w ac ad az r1s r2s αs tvs : ZMod r) : Type _ :=
  { t : ZMod r × ZMod r × ZMod r //
      acceptsQuery P w ac ad az r1s r2s αs (ecMul tvs P) t }

/-- Exact linear characterization of `acceptsQuery` on `<P>`. -/
theorem acceptsQuery_subgroup_iff (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1 r2 α tv : ZMod r) (hw : w ≠ 0) (hndh : r1 ≠ r2)
    (t : ZMod r × ZMod r × ZMod r) :
    acceptsQuery P w ac ad az r1 r2 α (ecMul tv P) t ↔
    t.1 + α * t.2.1 = targetLinComb w ac ad r1 r2 α tv := by
  have hΔ : (r2 - r1) * w ≠ 0 := nonDH_delta_ne_zero hw hndh
  unfold acceptsQuery targetLinComb
  rw [cs_nonDH_tag_formula P hordP]
  constructor
  · intro heq
    have hsc := ecMul_injective P hordP hP heq
    have hmul : (t.1 + α * t.2.1) * ((r2 - r1) * w) = tv - r1 * (ac + α * ad) := by
      linear_combination hsc
    calc t.1 + α * t.2.1
        = (t.1 + α * t.2.1) * ((r2 - r1) * w) * ((r2 - r1) * w)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hΔ, mul_one]
      _ = (tv - r1 * (ac + α * ad)) * ((r2 - r1) * w)⁻¹ := by rw [hmul]
  · intro hlin
    congr 1
    have hmul : (r2 - r1) * w * (t.1 + α * t.2.1) = tv - r1 * (ac + α * ad) := by
      rw [hlin, mul_comm ((r2 - r1) * w), mul_assoc, inv_mul_cancel₀ hΔ, mul_one]
    linear_combination hmul

/-- **Exact `r^2` Conditional Fiber Bijection**:
    Given `pk` AND non-DH challenge tag `v* = [tv*]P` at `α*`, the surviving secret-key fiber
    is in explicit bijection with `ZMod r × ZMod r` (free parameters `(y2, z2)`). -/
def csCondFiberEquiv (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1s r2s αs tvs : ZMod r) (hw : w ≠ 0) (hndh : r1s ≠ r2s) :
    (ZMod r × ZMod r) ≃ CSCondFiber P w ac ad az r1s r2s αs tvs where
  toFun p :=
    ⟨(targetLinComb w ac ad r1s r2s αs tvs - αs * p.1, p.1, p.2), by
      rw [acceptsQuery_subgroup_iff P hordP hP w ac ad az r1s r2s αs tvs hw hndh]
      dsimp only
      ring⟩
  invFun s := s.1.2
  left_inv p := by rcases p with ⟨y2, z2⟩; rfl
  right_inv s := by
    rcases s with ⟨⟨x2, y2, z2⟩, hs⟩
    have hlin := (acceptsQuery_subgroup_iff P hordP hP w ac ad az r1s r2s αs tvs hw hndh
      (x2, y2, z2)).mp hs
    dsimp only at hlin
    apply Subtype.ext
    dsimp only
    ext
    · linear_combination -hlin
    · rfl
    · rfl

/-- **Exact Conditional Fiber Cardinality**: `|CSCondFiber| = r^2`. -/
theorem csCondFiber_card (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1s r2s αs tvs : ZMod r) (hw : w ≠ 0) (hndh : r1s ≠ r2s)
    [Fintype (CSCondFiber P w ac ad az r1s r2s αs tvs)] :
    Fintype.card (CSCondFiber P w ac ad az r1s r2s αs tvs) = r ^ 2 := by
  rw [← Fintype.card_congr (csCondFiberEquiv P hordP hP w ac ad az r1s r2s αs tvs hw hndh)]
  simp [Fintype.card_prod, ZMod.card, sq]

/-- Conditional acceptance predicate on the `r^2`-element `(y2, z2)` space conditioned on
    the non-DH challenge tag `v* = [tv*]P` at `α*`. -/
abbrev condAcceptsQuery (P : G) (w ac ad az r1s r2s αs tvs r1 r2 α : ZMod r) (v : G)
    (p : ZMod r × ZMod r) : Prop :=
  csTag (condFiberKey w ac ad az r1s r2s αs tvs p) (ecMul r1 P) (ecMul r2 (ecMul w P)) α = v

/-- **Unique `y2` Given `z2` Under Conditional Non-DH Challenge Tag (`α ≠ α*`)**:
    Via `vandermondeEquiv`, once `x2 + α* * y2 = s*` is fixed by the challenge tag, any invalid
    non-DH query with distinct hash `α ≠ α*` pins down `y2` uniquely! -/
theorem cs_cond_query_unique_y2 (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1s r2s αs tvs r1 r2 α : ZMod r) (v : G)
    (hw : w ≠ 0) (hndh : r1 ≠ r2) (hα : α ≠ αs) (y2 y2' z2 : ZMod r)
    (h1 : condAcceptsQuery P w ac ad az r1s r2s αs tvs r1 r2 α v (y2, z2))
    (h2 : condAcceptsQuery P w ac ad az r1s r2s αs tvs r1 r2 α v (y2', z2)) :
    y2 = y2' := by
  unfold condAcceptsQuery condFiberKey at h1 h2
  rw [cs_nonDH_tag_formula P hordP] at h1 h2
  have hsc := ecMul_injective P hordP hP (h1.trans h2.symm)
  dsimp only at hsc
  have hΔ : (r2 - r1) * w ≠ 0 := nonDH_delta_ne_zero hw hndh
  have hlin1 : (targetLinComb w ac ad r1s r2s αs tvs - αs * y2) + α * y2 =
      (targetLinComb w ac ad r1s r2s αs tvs - αs * y2') + α * y2' := by
    have hmul : (r2 - r1) * w * (((targetLinComb w ac ad r1s r2s αs tvs - αs * y2) + α * y2) -
        ((targetLinComb w ac ad r1s r2s αs tvs - αs * y2') + α * y2')) = 0 := by
      linear_combination hsc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hΔ)
  -- Apply Vandermonde injectivity on (x2, y2) vs (x2', y2') with equal αs- and α-evaluations
  let sstar := targetLinComb w ac ad r1s r2s αs tvs
  have hvand : vandermondeEquiv αs α hα.symm (sstar - αs * y2, y2) =
      vandermondeEquiv αs α hα.symm (sstar - αs * y2', y2') := by
    simp only [vandermondeEquiv, Equiv.coe_fn_mk]
    ext
    · ring
    · exact hlin1
  have hpair := (vandermondeEquiv αs α hα.symm).injective hvand
  exact congrArg Prod.snd hpair

/-- **Conditional Invalid-Query Acceptance Count `≤ r` (Given Non-DH Challenge Tag `v*`)**:
    At most `r` of the `r^2` conditional fiber keys accept any invalid query with `α ≠ α*`. -/
theorem cs_cond_query_card_le (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1s r2s αs tvs r1 r2 α : ZMod r) (v : G)
    (hw : w ≠ 0) (hndh : r1 ≠ r2) (hα : α ≠ αs) :
    (Finset.univ.filter (fun p : ZMod r × ZMod r =>
      condAcceptsQuery P w ac ad az r1s r2s αs tvs r1 r2 α v p)).card ≤ r := by
  have hinj : Set.InjOn (fun p : ZMod r × ZMod r => p.2)
      ↑(Finset.univ.filter (fun p : ZMod r × ZMod r =>
        condAcceptsQuery P w ac ad az r1s r2s αs tvs r1 r2 α v p)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases a with ⟨ay, az'⟩; rcases b with ⟨by', bz'⟩
    dsimp only at hab; subst hab
    have hy := cs_cond_query_unique_y2 P hordP hP w ac ad az r1s r2s αs tvs r1 r2 α v
      hw hndh hα ay by' az' ha hb
    subst hy; rfl
  calc (Finset.univ.filter (fun p : ZMod r × ZMod r =>
          condAcceptsQuery P w ac ad az r1s r2s αs tvs r1 r2 α v p)).card
      = ((Finset.univ.filter (fun p : ZMod r × ZMod r =>
          condAcceptsQuery P w ac ad az r1s r2s αs tvs r1 r2 α v p)).image (fun p => p.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (ZMod r)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = r := ZMod.card r

/-- **Conditional Invalid-Query Acceptance Probability `≤ 1/r` (Even Given Non-DH Challenge Tag `v*`)**. -/
theorem cs_cond_query_prob_le (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1s r2s αs tvs r1 r2 α : ZMod r) (v : G)
    (hw : w ≠ 0) (hndh : r1 ≠ r2) (hα : α ≠ αs) :
    ((Finset.univ.filter (fun p : ZMod r × ZMod r =>
      condAcceptsQuery P w ac ad az r1s r2s αs tvs r1 r2 α v p)).card : ℚ) / ((r : ℚ) ^ 2) ≤
    1 / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hle : ((Finset.univ.filter (fun p : ZMod r × ZMod r =>
      condAcceptsQuery P w ac ad az r1s r2s αs tvs r1 r2 α v p)).card : ℚ) ≤ (r : ℚ) := by
    exact_mod_cast cs_cond_query_card_le P hordP hP w ac ad az r1s r2s αs tvs r1 r2 α v hw hndh hα
  calc ((Finset.univ.filter (fun p : ZMod r × ZMod r =>
          condAcceptsQuery P w ac ad az r1s r2s αs tvs r1 r2 α v p)).card : ℚ) / ((r : ℚ) ^ 2)
      ≤ (r : ℚ) / ((r : ℚ) ^ 2) := div_le_div_of_nonneg_right hle (by positivity)
    _ = 1 / (r : ℚ) := by field_simp [ne_of_gt hr_pos]

/-- **Exact Conditional Acceptance Count `= r` and Probability `= 1/r` on `<P>`** (`α ≠ α*`). -/
theorem cs_cond_query_prob_eq_on_subgroup (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1s r2s αs tvs r1 r2 α tv : ZMod r)
    (hw : w ≠ 0) (hndh : r1 ≠ r2) (hα : α ≠ αs) :
    ((Finset.univ.filter (fun p : ZMod r × ZMod r =>
      condAcceptsQuery P w ac ad az r1s r2s αs tvs r1 r2 α (ecMul tv P) p)).card : ℚ) /
      ((r : ℚ) ^ 2) =
    1 / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hΔ : (r2 - r1) * w ≠ 0 := nonDH_delta_ne_zero hw hndh
  have hαd : α - αs ≠ 0 := sub_ne_zero.mpr hα
  let sstar := targetLinComb w ac ad r1s r2s αs tvs
  let sqry := targetLinComb w ac ad r1 r2 α tv
  let y0 := (sqry - sstar) * (α - αs)⁻¹
  have hcard :
      (Finset.univ.filter (fun p : ZMod r × ZMod r =>
        condAcceptsQuery P w ac ad az r1s r2s αs tvs r1 r2 α (ecMul tv P) p)).card =
      (Finset.univ : Finset (ZMod r)).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases a with ⟨ay, az'⟩; rcases b with ⟨by', bz'⟩
      dsimp only at hab; subst hab
      have hy := cs_cond_query_unique_y2 P hordP hP w ac ad az r1s r2s αs tvs r1 r2 α
        (ecMul tv P) hw hndh hα ay by' az' ha hb
      subst hy; rfl
    · intro z2 _
      refine ⟨(y0, z2), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold condAcceptsQuery condFiberKey
      rw [cs_nonDH_tag_formula P hordP]
      dsimp only
      congr 1
      have hy_eq : (sstar - αs * y0) + α * y0 = sqry := by
        have h1 : (sstar - αs * y0) + α * y0 = sstar + y0 * (α - αs) := by ring
        rw [h1]
        dsimp only [y0]
        rw [mul_assoc, inv_mul_cancel₀ hαd, mul_one]
        ring
      have hlin : (r2 - r1) * w * ((sstar - αs * y0) + α * y0) = tv - r1 * (ac + α * ad) := by
        rw [hy_eq]
        dsimp only [sqry, targetLinComb]
        rw [mul_comm ((r2 - r1) * w), mul_assoc, inv_mul_cancel₀ hΔ, mul_one]
      linear_combination hlin
  rw [hcard, Finset.card_univ, ZMod.card]
  field_simp [ne_of_gt hr_pos]

/-- **Conditional `q_D`-Query CCA2 Invalid-Ciphertext Union Bound (`≤ q_D/r`)**:
    Even conditioned on the public key AND the non-DH challenge tag `v* = [tv*]P` at `α*`,
    the probability over the `r^2` conditional fiber that ANY of `q_D` invalid non-DH decryption
    queries (each with `α_j ≠ α*`) is accepted is at most `q_D / r`! -/
theorem cs_cond_qD_union_bound (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1s r2s αs tvs : ZMod r) (hw : w ≠ 0) (q_D : ℕ)
    (r1s' r2s' αs' : Fin q_D → ZMod r) (vs' : Fin q_D → G)
    (hndh : ∀ j : Fin q_D, r1s' j ≠ r2s' j) (hα : ∀ j : Fin q_D, αs' j ≠ αs) :
    ((Finset.univ.filter (fun p : ZMod r × ZMod r =>
      ∃ j : Fin q_D,
        condAcceptsQuery P w ac ad az r1s r2s αs tvs (r1s' j) (r2s' j) (αs' j) (vs' j) p)).card : ℚ) /
      ((r : ℚ) ^ 2) ≤
    (q_D : ℚ) / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hsub :
      Finset.univ.filter (fun p : ZMod r × ZMod r =>
        ∃ j : Fin q_D,
          condAcceptsQuery P w ac ad az r1s r2s αs tvs (r1s' j) (r2s' j) (αs' j) (vs' j) p) ⊆
      Finset.univ.biUnion (fun j : Fin q_D =>
        Finset.univ.filter (fun p : ZMod r × ZMod r =>
          condAcceptsQuery P w ac ad az r1s r2s αs tvs (r1s' j) (r2s' j) (αs' j) (vs' j) p)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hcard :
      (Finset.univ.filter (fun p : ZMod r × ZMod r =>
        ∃ j : Fin q_D,
          condAcceptsQuery P w ac ad az r1s r2s αs tvs (r1s' j) (r2s' j) (αs' j) (vs' j) p)).card ≤
      q_D * r := by
    calc (Finset.univ.filter (fun p : ZMod r × ZMod r =>
            ∃ j : Fin q_D,
              condAcceptsQuery P w ac ad az r1s r2s αs tvs (r1s' j) (r2s' j) (αs' j) (vs' j) p)).card
        ≤ (Finset.univ.biUnion (fun j : Fin q_D =>
            Finset.univ.filter (fun p : ZMod r × ZMod r =>
              condAcceptsQuery P w ac ad az r1s r2s αs tvs (r1s' j) (r2s' j) (αs' j) (vs' j) p))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j : Fin q_D, (Finset.univ.filter (fun p : ZMod r × ZMod r =>
            condAcceptsQuery P w ac ad az r1s r2s αs tvs (r1s' j) (r2s' j) (αs' j) (vs' j) p)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin q_D, r := by
          apply Finset.sum_le_sum
          intro j _
          exact cs_cond_query_card_le P hordP hP w ac ad az r1s r2s αs tvs
            (r1s' j) (r2s' j) (αs' j) (vs' j) hw (hndh j) (hα j)
      _ = q_D * r := by simp
  have hq : ((Finset.univ.filter (fun p : ZMod r × ZMod r =>
      ∃ j : Fin q_D,
        condAcceptsQuery P w ac ad az r1s r2s αs tvs (r1s' j) (r2s' j) (αs' j) (vs' j) p)).card : ℚ) ≤
      (q_D : ℚ) * (r : ℚ) := by
    exact_mod_cast hcard
  calc ((Finset.univ.filter (fun p : ZMod r × ZMod r =>
          ∃ j : Fin q_D,
            condAcceptsQuery P w ac ad az r1s r2s αs tvs (r1s' j) (r2s' j) (αs' j) (vs' j) p)).card : ℚ) /
          ((r : ℚ) ^ 2)
      ≤ ((q_D : ℚ) * (r : ℚ)) / ((r : ℚ) ^ 2) := div_le_div_of_nonneg_right hq (by positivity)
    _ = (q_D : ℚ) / (r : ℚ) := by field_simp [ne_of_gt hr_pos]

end ConditionalCCA2

-- ============================================================================
-- Section 6: Exact Zero-TVD Non-DH Message Hiding & Finite IND-CCA2 -> DDH Bound
-- ============================================================================

section MessageHidingAndDDH

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Challenge payload `e* = m + Λ_z(u1*, u2*)` for a fiber key with parameter `z2`. -/
def csNonDHPayload (P : G) (w ac ad az r1s r2s : ZMod r)
    (x2 y2 z2 : ZMod r) (m : G) : G :=
  m + csMask (fiberKey w ac ad az (x2, y2, z2)) (ecMul r1s P) (ecMul r2s (ecMul w P))

/-- Explicit `z2`-shift bijection on `ZMod r` transforming `e*(m0, z2)` into `e*(m1, z2')`. -/
def z2ShiftEquiv (w r1s r2s μ0 μ1 : ZMod r) : ZMod r ≃ ZMod r where
  toFun z2 := z2 + (μ0 - μ1) * ((r2s - r1s) * w)⁻¹
  invFun z2' := z2' - (μ0 - μ1) * ((r2s - r1s) * w)⁻¹
  left_inv z2 := by ring
  right_inv z2' := by ring

/-- Payload identity under `z2ShiftEquiv`: encrypting `m1 = [μ1]P` with shifted `z2'`
    yields the EXACT same ciphertext element `e*` as encrypting `m0 = [μ0]P` with `z2`! -/
theorem cs_nonDH_payload_shift (P : G) (hordP : r • P = 0)
    (w ac ad az r1s r2s x2 y2 z2 μ0 μ1 : ZMod r)
    (hw : w ≠ 0) (hndh : r1s ≠ r2s) :
    csNonDHPayload P w ac ad az r1s r2s x2 y2 (z2ShiftEquiv w r1s r2s μ0 μ1 z2) (ecMul μ1 P) =
    csNonDHPayload P w ac ad az r1s r2s x2 y2 z2 (ecMul μ0 P) := by
  have hΔ : (r2s - r1s) * w ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hndh.symm) hw
  unfold csNonDHPayload
  rw [cs_nonDH_mask_formula P hordP, cs_nonDH_mask_formula P hordP]
  dsimp only [z2ShiftEquiv, Equiv.coe_fn_mk]
  rw [← ecMul_add P hordP, ← ecMul_add P hordP]
  congr 1
  have hshift : (r2s - r1s) * w * ((μ0 - μ1) * ((r2s - r1s) * w)⁻¹) = μ0 - μ1 := by
    rw [mul_comm ((r2s - r1s) * w), mul_assoc, inv_mul_cancel₀ hΔ, mul_one]
  linear_combination hshift

/-- **Exact Zero-TVD Non-DH Message Hiding Over `z2 ∈ ZMod r`**:
    For ANY non-DH challenge `(u1* = [r1*]P, u2* = [r2*]([w]P))` (`r1* ≠ r2*`, `w ≠ 0`),
    ANY two subgroup messages `m0 = [μ0]P`, `m1 = [μ1]P`, ANY `(x2, y2)`, and ANY distinguisher
    `D : G → Bool`, the statistical distance (TVD in `ℚ`) between `e*(m0)` and `e*(m1)` is `0`! -/
theorem cs_nonDH_zero_tvd_message_hiding (P : G) (hordP : r • P = 0)
    (w ac ad az r1s r2s x2 y2 μ0 μ1 : ZMod r) (hw : w ≠ 0) (hndh : r1s ≠ r2s)
    (D : G → Bool) :
    |(((Finset.univ.filter (fun z2 : ZMod r =>
        D (csNonDHPayload P w ac ad az r1s r2s x2 y2 z2 (ecMul μ0 P)) = true)).card : ℚ) / (r : ℚ)) -
     (((Finset.univ.filter (fun z2 : ZMod r =>
        D (csNonDHPayload P w ac ad az r1s r2s x2 y2 z2 (ecMul μ1 P)) = true)).card : ℚ) / (r : ℚ))| = 0 := by
  let e := z2ShiftEquiv w r1s r2s μ0 μ1
  have hcard :
      (Finset.univ.filter (fun z2 : ZMod r =>
        D (csNonDHPayload P w ac ad az r1s r2s x2 y2 z2 (ecMul μ0 P)) = true)).card =
      (Finset.univ.filter (fun z2 : ZMod r =>
        D (csNonDHPayload P w ac ad az r1s r2s x2 y2 z2 (ecMul μ1 P)) = true)).card := by
    refine Finset.card_bij (fun z2 _ => e z2) ?_ ?_ ?_
    · intro z2 hz2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz2 ⊢
      rw [cs_nonDH_payload_shift P hordP w ac ad az r1s r2s x2 y2 z2 μ0 μ1 hw hndh]
      exact hz2
    · intro a _ b _ hab
      exact e.injective hab
    · intro z2' hz2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz2'
      refine ⟨e.symm z2', ?_, e.apply_symm_apply z2'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsh := cs_nonDH_payload_shift P hordP w ac ad az r1s r2s x2 y2 (e.symm z2') μ0 μ1 hw hndh
      rw [e.apply_symm_apply z2'] at hsh
      rw [← hsh]
      exact hz2'
  rw [hcard, sub_self, abs_zero]

/-- **Exact Zero-TVD Message Hiding Over the Entire `r^2` Conditional Fiber**:
    Even conditioned on BOTH the public key `pk` AND the non-DH challenge tag `v* = [tv*]P`
    (with `(y2, z2)` uniform over `ZMod r × ZMod r` and `x2 = s* - α* * y2`), ANY distinguisher
    `D : G → Bool` seeing `e*` has exact statistical distance `0` between `m0 = [μ0]P` and `m1 = [μ1]P`! -/
theorem cs_cond_fiber_zero_tvd_message_hiding (P : G) (hordP : r • P = 0)
    (w ac ad az r1s r2s αs tvs μ0 μ1 : ZMod r) (hw : w ≠ 0) (hndh : r1s ≠ r2s)
    (D : G → Bool) :
    |(((Finset.univ.filter (fun p : ZMod r × ZMod r =>
        D (ecMul μ0 P + csMask (condFiberKey w ac ad az r1s r2s αs tvs p)
          (ecMul r1s P) (ecMul r2s (ecMul w P))) = true)).card : ℚ) / ((r : ℚ) ^ 2)) -
     (((Finset.univ.filter (fun p : ZMod r × ZMod r =>
        D (ecMul μ1 P + csMask (condFiberKey w ac ad az r1s r2s αs tvs p)
          (ecMul r1s P) (ecMul r2s (ecMul w P))) = true)).card : ℚ) / ((r : ℚ) ^ 2))| = 0 := by
  let e := z2ShiftEquiv w r1s r2s μ0 μ1
  have hcard :
      (Finset.univ.filter (fun p : ZMod r × ZMod r =>
        D (ecMul μ0 P + csMask (condFiberKey w ac ad az r1s r2s αs tvs p)
          (ecMul r1s P) (ecMul r2s (ecMul w P))) = true)).card =
      (Finset.univ.filter (fun p : ZMod r × ZMod r =>
        D (ecMul μ1 P + csMask (condFiberKey w ac ad az r1s r2s αs tvs p)
          (ecMul r1s P) (ecMul r2s (ecMul w P))) = true)).card := by
    refine Finset.card_bij (fun p _ => (p.1, e p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hsh := cs_nonDH_payload_shift P hordP w ac ad az r1s r2s
        (targetLinComb w ac ad r1s r2s αs tvs - αs * p.1) p.1 p.2 μ0 μ1 hw hndh
      unfold csNonDHPayload at hsh
      unfold condFiberKey at hp ⊢
      dsimp only at hp ⊢
      rw [hsh]
      exact hp
    · intro a _ b _ hab
      rcases a with ⟨ay, az'⟩; rcases b with ⟨by', bz'⟩
      dsimp only at hab
      have hy : ay = by' := congrArg Prod.fst hab
      have hz : az' = bz' := e.injective (congrArg Prod.snd hab)
      subst hy; subst hz; rfl
    · intro p' hp'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      refine ⟨(p'.1, e.symm p'.2), ?_, by ext; rfl; exact e.apply_symm_apply p'.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsh := cs_nonDH_payload_shift P hordP w ac ad az r1s r2s
        (targetLinComb w ac ad r1s r2s αs tvs - αs * p'.1) p'.1 (e.symm p'.2) μ0 μ1 hw hndh
      unfold csNonDHPayload at hsh
      rw [e.apply_symm_apply p'.2] at hsh
      unfold condFiberKey at hp' ⊢
      dsimp only at hp' ⊢
      rw [← hsh]
      exact hp'
  rw [hcard, sub_self, abs_zero]

/-- **Exact `1/2` Ideal Non-DH Guessing Probability**:
    Over uniform challenge bit `b ∈ Bool` and uniform `z2 ∈ ZMod r`, ANY adversary `A : G → Bool`
    guessing `b` from the non-DH challenge payload `e*(m_b)` succeeds with probability EXACTLY `1/2`! -/
theorem cs_nonDH_ideal_guess_prob_half (P : G) (hordP : r • P = 0)
    (w ac ad az r1s r2s x2 y2 μ0 μ1 : ZMod r) (hw : w ≠ 0) (hndh : r1s ≠ r2s)
    (A : G → Bool) :
    ((Finset.univ.filter (fun bz : Bool × ZMod r =>
      A (csNonDHPayload P w ac ad az r1s r2s x2 y2 bz.2
        (ecMul (if bz.1 then μ1 else μ0) P)) = bz.1)).card : ℚ) / (2 * (r : ℚ)) = 1 / 2 := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  let S0 := Finset.univ.filter (fun z2 : ZMod r =>
    A (csNonDHPayload P w ac ad az r1s r2s x2 y2 z2 (ecMul μ0 P)) = false)
  let S1 := Finset.univ.filter (fun z2 : ZMod r =>
    A (csNonDHPayload P w ac ad az r1s r2s x2 y2 z2 (ecMul μ1 P)) = true)
  let S0T := Finset.univ.filter (fun z2 : ZMod r =>
    A (csNonDHPayload P w ac ad az r1s r2s x2 y2 z2 (ecMul μ0 P)) = true)
  -- Zero TVD gives |S1| = |S0T|
  let e := z2ShiftEquiv w r1s r2s μ0 μ1
  have hS1_eq_S0T : S1.card = S0T.card := by
    refine (Finset.card_bij (fun z2 _ => e z2) ?_ ?_ ?_).symm
    · intro z2 hz2
      simp only [S0T, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hz2 ⊢
      rw [cs_nonDH_payload_shift P hordP w ac ad az r1s r2s x2 y2 z2 μ0 μ1 hw hndh]
      exact hz2
    · intro a _ b _ hab; exact e.injective hab
    · intro z2' hz2'
      simp only [S0T, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hz2'
      refine ⟨e.symm z2', ?_, e.apply_symm_apply z2'⟩
      simp only [S0T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsh := cs_nonDH_payload_shift P hordP w ac ad az r1s r2s x2 y2 (e.symm z2') μ0 μ1 hw hndh
      rw [e.apply_symm_apply z2'] at hsh
      rw [← hsh]
      exact hz2'
  -- |S0| + |S0T| = r
  have hcompl : S0.card + S0T.card = r := by
    have hdisj : Disjoint S0 S0T := by
      rw [Finset.disjoint_left]
      intro z2 h0 h1
      simp only [S0, S0T, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      rw [h0] at h1
      exact Bool.false_ne_true h1
    have hunion : S0 ∪ S0T = Finset.univ := by
      ext z2
      simp only [S0, S0T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases A (csNonDHPayload P w ac ad az r1s r2s x2 y2 z2 (ecMul μ0 P)) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  -- Partition winning pairs (b, z2) into b = false (S0) and b = true (S1)
  have htotal :
      (Finset.univ.filter (fun bz : Bool × ZMod r =>
        A (csNonDHPayload P w ac ad az r1s r2s x2 y2 bz.2
          (ecMul (if bz.1 then μ1 else μ0) P)) = bz.1)).card = S0.card + S1.card := by
    let F0 := S0.map ⟨fun z2 => (false, z2), fun _ _ h => congrArg Prod.snd h⟩
    let F1 := S1.map ⟨fun z2 => (true, z2), fun _ _ h => congrArg Prod.snd h⟩
    have hdisjF : Disjoint F0 F1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [F0, F1, Finset.mem_map, Function.Embedding.coeFn_mk] at hx0 hx1
      rcases hx0 with ⟨_, _, rfl⟩
      rcases hx1 with ⟨_, _, h⟩
      exact Bool.noConfusion (congrArg Prod.fst h)
    have heqF :
        Finset.univ.filter (fun bz : Bool × ZMod r =>
          A (csNonDHPayload P w ac ad az r1s r2s x2 y2 bz.2
            (ecMul (if bz.1 then μ1 else μ0) P)) = bz.1) = F0 ∪ F1 := by
      ext ⟨b, z2⟩
      cases b
      · constructor
        · intro h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte] at h
          exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨z2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
        · intro h
          rcases Finset.mem_union.mp h with h0 | h1
          · rcases Finset.mem_map.mp h0 with ⟨z', hz', heq⟩
            have hze : z' = z2 := congrArg Prod.snd heq
            subst hze
            simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte]
            exact hz'
          · rcases Finset.mem_map.mp h1 with ⟨_, _, heq⟩
            exact Bool.noConfusion (congrArg Prod.fst heq)
      · constructor
        · intro h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte] at h
          exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨z2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
        · intro h
          rcases Finset.mem_union.mp h with h0 | h1
          · rcases Finset.mem_map.mp h0 with ⟨_, _, heq⟩
            exact Bool.noConfusion (congrArg Prod.fst heq)
          · rcases Finset.mem_map.mp h1 with ⟨z', hz', heq⟩
            have hze : z' = z2 := congrArg Prod.snd heq
            subst hze
            simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte]
            exact hz'
    rw [heqF, Finset.card_union_of_disjoint hdisjF, Finset.card_map, Finset.card_map]
  rw [htotal, hS1_eq_S0T, hcompl]
  field_simp [ne_of_gt hr_pos]

omit [Fact r.Prime] in
/-- **Finite IND-CCA2 → DDH Game-Hopping Bound**:
    If `|p_real - p_nonDH| ≤ adv_DDH` (DDH hop), `|p_nonDH - p_ideal| ≤ q_D / r`
    (conditional invalid-ciphertext rejection hop), and `p_ideal = 1/2` (zero-TVD message hiding),
    then `|p_real - 1/2| ≤ adv_DDH + q_D / r`. -/
theorem cs_ind_cca2_ddh_bound (p_real p_nonDH p_ideal adv_DDH : ℚ) (q_D : ℕ)
    (hddh : |p_real - p_nonDH| ≤ adv_DDH)
    (hrej : |p_nonDH - p_ideal| ≤ (q_D : ℚ) / (r : ℚ))
    (hideal : p_ideal = 1 / 2) :
    |p_real - 1 / 2| ≤ adv_DDH + (q_D : ℚ) / (r : ℚ) := by
  rw [← hideal]
  have htri : |p_real - p_ideal| ≤ |p_real - p_nonDH| + |p_nonDH - p_ideal| := by
    have hsplit : p_real - p_ideal = (p_real - p_nonDH) + (p_nonDH - p_ideal) := by ring
    rw [hsplit]
    exact abs_add_le (p_real - p_nonDH) (p_nonDH - p_ideal)
  linarith

/-- **End-to-End Concrete IND-CCA2 → DDH Bound**:
    Directly wires the conditional `q_D`-query bad-event union bound (`cs_cond_qD_union_bound`)
    and exact `1/2` non-DH ideal guessing probability (`cs_nonDH_ideal_guess_prob_half`) into
    the finite IND-CCA2 security bound `|p_real - 1/2| ≤ adv_DDH + q_D / r`! -/
theorem cs_ind_cca2_concrete_ddh_bound [DecidableEq G] (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (w ac ad az r1s r2s αs tvs x2 y2 μ0 μ1 : ZMod r) (hw : w ≠ 0) (hndh_ch : r1s ≠ r2s)
    (q_D : ℕ) (r1s' r2s' αs' : Fin q_D → ZMod r) (vs' : Fin q_D → G)
    (hndh : ∀ j : Fin q_D, r1s' j ≠ r2s' j) (hα : ∀ j : Fin q_D, αs' j ≠ αs)
    (A : G → Bool) (p_real p_nonDH adv_DDH : ℚ)
    (hddh : |p_real - p_nonDH| ≤ adv_DDH)
    (hdiff_lemma :
      |p_nonDH - ((Finset.univ.filter (fun bz : Bool × ZMod r =>
        A (csNonDHPayload P w ac ad az r1s r2s x2 y2 bz.2
          (ecMul (if bz.1 then μ1 else μ0) P)) = bz.1)).card : ℚ) / (2 * (r : ℚ))| ≤
      ((Finset.univ.filter (fun p : ZMod r × ZMod r =>
        ∃ j : Fin q_D,
          condAcceptsQuery P w ac ad az r1s r2s αs tvs (r1s' j) (r2s' j) (αs' j) (vs' j) p)).card : ℚ) /
        ((r : ℚ) ^ 2)) :
    |p_real - 1 / 2| ≤ adv_DDH + (q_D : ℚ) / (r : ℚ) := by
  have hbad := cs_cond_qD_union_bound P hordP hP w ac ad az r1s r2s αs tvs hw q_D
    r1s' r2s' αs' vs' hndh hα
  have hideal := cs_nonDH_ideal_guess_prob_half P hordP w ac ad az r1s r2s x2 y2 μ0 μ1 hw hndh_ch A
  exact cs_ind_cca2_ddh_bound (r := r) p_real p_nonDH
    (((Finset.univ.filter (fun bz : Bool × ZMod r =>
      A (csNonDHPayload P w ac ad az r1s r2s x2 y2 bz.2
        (ecMul (if bz.1 then μ1 else μ0) P)) = bz.1)).card : ℚ) / (2 * (r : ℚ)))
    adv_DDH q_D hddh (hdiff_lemma.trans hbad) hideal

end MessageHidingAndDDH

end CramerShoupINDCCA2
