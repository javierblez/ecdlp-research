import Mathlib

open Finset
open scoped Classical

/-!
# T-2479 (partial): Cramer-Shoup IND-CCA2 encryption

Over a prime `r` and any `[AddCommGroup G]` with `r • P = 0`, `P ≠ 0`:
* scalar multiplication `ecMul a Q = a.val • Q` and its prime-order lemmas;
* Cramer-Shoup public key, encryption, decryption check, completeness, projective mask
  invariance, the exact r^3 secret-key fiber Equiv, the 2x2 Vandermonde Equiv, and the
  non-DH mask bijection.
-/

namespace CramerShoup

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-! ## Prime-order group arithmetic over `[AddCommGroup G]` -/

/-- Scalar multiplication by `a : ZMod r` in an additive group `G`: `a.val • Q`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  unfold ecMul
  rw [ZMod.val_zero, zero_nsmul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  have hr : 1 < r := (Fact.out : Nat.Prime r).one_lt
  unfold ecMul
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr, one_nsmul]

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_natCast (Q : G) (hord : r • Q = 0) (m : ℕ) : ecMul (m : ZMod r) Q = m • Q := by
  unfold ecMul
  rw [ZMod.val_natCast, nsmul_mod_eq Q hord m]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul
  rw [ZMod.val_add, nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -(ecMul a Q) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord a (-b), ecMul_neg Q hord b, ← sub_eq_add_neg]

omit [Fact (Nat.Prime r)] in
theorem ecMul_add_point (a : ZMod r) (A B : G) :
    ecMul a (A + B) = ecMul a A + ecMul a B :=
  smul_add a.val A B

omit [Fact (Nat.Prime r)] in
theorem ord_ecMul (Q : G) (hord : r • Q = 0) (a : ZMod r) : r • ecMul a Q = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm a.val r, mul_nsmul, hord, nsmul_zero]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      unfold ecMul
      exact nsmul_zero _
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

theorem ecMul_solve_of_ord (P Q : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c d : ZMod r) (hd : d ≠ 0) (heq : ecMul d Q = ecMul c P) :
    ecMul (c / d) P = Q := by
  have h1 : ecMul d⁻¹ (ecMul d Q) = ecMul d⁻¹ (ecMul c P) := congrArg (ecMul d⁻¹) heq
  rw [← ecMul_mul Q hordQ, inv_mul_cancel₀ hd, ecMul_one] at h1
  rw [← ecMul_mul P hordP, mul_comm d⁻¹ c, ← div_eq_mul_inv] at h1
  exact h1.symm


/-! ## Cramer-Shoup encryption over `[AddCommGroup G]` -/

/-- Second generator `g2 = [β]P`. -/
def g2 (P : G) (β : ZMod r) : G := ecMul β P

/-- Public key components `c = [x1]P + [x2]g2`, `d = [y1]P + [y2]g2`, `h = [z1]P + [z2]g2`. -/
def csC (P : G) (β x1 x2 : ZMod r) : G := ecMul x1 P + ecMul x2 (g2 P β)
def csD (P : G) (β y1 y2 : ZMod r) : G := ecMul y1 P + ecMul y2 (g2 P β)
def csH (P : G) (β z1 z2 : ZMod r) : G := ecMul z1 P + ecMul z2 (g2 P β)

/-- Cramer-Shoup ciphertext `(u1, u2, e, v)` for randomness `k`, hash challenge `α`, message `m`. -/
def csEnc (P : G) (β : ZMod r) (c d h m : G) (k α : ZMod r) : G × G × G × G :=
  (ecMul k P, ecMul k (g2 P β), ecMul k h + m, ecMul k c + ecMul (k * α) d)

/-- Decryption acceptance check: `v = [x1 + α y1]u1 + [x2 + α y2]u2`. -/
def csCheck (u1 u2 v : G) (x1 x2 y1 y2 α : ZMod r) : Prop :=
  v = ecMul (x1 + α * y1) u1 + ecMul (x2 + α * y2) u2

/-- **Cramer-Shoup completeness**: an honestly encrypted ciphertext passes the decryption
check `v = [x1 + α y1]u1 + [x2 + α y2]u2`. -/
theorem cs_complete (P : G) (β x1 x2 y1 y2 z1 z2 k α : ZMod r) (m : G) (hP : r • P = 0) :
    csCheck (csEnc P β (csC P β x1 x2) (csD P β y1 y2) (csH P β z1 z2) m k α).1
      (csEnc P β (csC P β x1 x2) (csD P β y1 y2) (csH P β z1 z2) m k α).2.1
      (csEnc P β (csC P β x1 x2) (csD P β y1 y2) (csH P β z1 z2) m k α).2.2.2
      x1 x2 y1 y2 α := by
  unfold csCheck csEnc csC csD g2
  simp only [ecMul_add_point]
  simp only [← ecMul_mul P hP]
  have hL : ecMul (k * x1) P + ecMul (k * (x2 * β)) P +
      (ecMul ((k * α) * y1) P + ecMul ((k * α) * (y2 * β)) P)
      = ecMul (k * x1 + k * (x2 * β) + ((k * α) * y1 + (k * α) * (y2 * β))) P := by
    rw [← ecMul_add P hP, ← ecMul_add P hP, ← ecMul_add P hP]
  have hR : ecMul ((x1 + α * y1) * k) P + ecMul ((x2 + α * y2) * (k * β)) P
      = ecMul (((x1 + α * y1) * k) + ((x2 + α * y2) * (k * β))) P := by
    rw [← ecMul_add P hP]
  rw [hL, hR]
  congr 1
  ring

/-- **Projective mask invariance on valid DH tuples**: for `u1 = [k]P`, `u2 = [k]g2`, the
decryption mask `[z1]u1 + [z2]u2` equals `[k]h`. -/
theorem cs_mask_invariance (P : G) (β z1 z2 k : ZMod r) (hP : r • P = 0) :
    ecMul z1 (ecMul k P) + ecMul z2 (ecMul k (g2 P β)) = ecMul k (csH P β z1 z2) := by
  have h1 : ecMul z1 (ecMul k P) = ecMul (z1 * k) P := by rw [← ecMul_mul P hP]
  have h2 : ecMul z2 (ecMul k (g2 P β)) = ecMul (z2 * (k * β)) P := by
    unfold g2
    rw [← ecMul_mul P hP, ← ecMul_mul P hP]
  have h3 : ecMul k (csH P β z1 z2) = ecMul (k * z1) P + ecMul (k * (z2 * β)) P := by
    unfold csH g2
    rw [ecMul_add_point, ← ecMul_mul P hP, ← ecMul_mul P hP, ← ecMul_mul P hP]
  rw [h1, h2, h3]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- The public-key exponents in the basis `(P, g2)`: `(x1 + β x2, y1 + β y2, z1 + β z2)`. -/
def csKeyExp (β x1 x2 y1 y2 z1 z2 : ZMod r) : ZMod r × ZMod r × ZMod r :=
  (x1 + β * x2, y1 + β * y2, z1 + β * z2)

/-- **Exact r^3 secret-key fiber Equiv**: for a fixed public key exponent triple
`(c0, d0, h0)`, the set of 6-scalar secret keys with `csKeyExp = (c0, d0, h0)` is in
bijection with `(ZMod r)^3` via `(x2, y2, z2) ↦ (c0 - β x2, x2, d0 - β y2, y2, h0 - β z2, z2)`. -/
def csFiberEquiv (β c0 d0 h0 : ZMod r) :
    (ZMod r × ZMod r × ZMod r) ≃
      {k : ZMod r × ZMod r × ZMod r × ZMod r × ZMod r × ZMod r //
        csKeyExp β k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2 = (c0, d0, h0)} where
  toFun p :=
    ⟨(c0 - β * p.1, p.1, d0 - β * p.2.1, p.2.1, h0 - β * p.2.2, p.2.2), by
      unfold csKeyExp
      simp only [Prod.mk.injEq]
      constructor
      · ring
      · constructor <;> ring⟩
  invFun k := (k.1.2.1, k.1.2.2.2.1, k.1.2.2.2.2.2)
  left_inv p := by
    simp only
  right_inv k := by
    obtain ⟨⟨x1, x2, y1, y2, z1, z2⟩, hk⟩ := k
    simp only [csKeyExp, Prod.mk.injEq] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | rfl | trivial | (rw [← h1]; ring) | (rw [← h2]; ring) | (rw [← h3]; ring)

/-- **2x2 Vandermonde Equiv**: for `α1 ≠ α2`, the map
`(x2, y2) ↦ (x2 + α1 y2, x2 + α2 y2)` is a bijection of `(ZMod r)^2` (pairwise
independence of the two decryption-check linear forms). -/
def csVandermondeEquiv (α1 α2 : ZMod r) (hne : α1 ≠ α2) :
    (ZMod r × ZMod r) ≃ (ZMod r × ZMod r) where
  toFun p := (p.1 + α1 * p.2, p.1 + α2 * p.2)
  invFun q := ((α2 * q.1 - α1 * q.2) / (α2 - α1), (q.2 - q.1) / (α2 - α1))
  left_inv p := by
    have hd : α2 - α1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    ext
    · field_simp
      ring
    · field_simp
      ring
  right_inv q := by
    have hd : α2 - α1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    ext
    · field_simp
      ring
    · field_simp
      ring

/-- **Non-DH mask bijection**: for `u1 = [k1]P`, `u2 = [k2]g2` with `k2 * β ≠ 0`, the mask
`z2 ↦ [z1]u1 + [z2]u2` is injective on `ZMod r` (so the mask is uniform over its coset and
message hiding is exact). -/
theorem cs_mask_bijective (P : G) (β z1 k1 k2 : ZMod r) (hP : r • P = 0) (hPne : P ≠ 0)
    (hk2β : k2 * β ≠ 0) :
    Function.Injective (fun z2 : ZMod r =>
      ecMul z1 (ecMul k1 P) + ecMul z2 (ecMul k2 (g2 P β))) := by
  intro a b hab
  have hg2ord : r • (g2 P β) = 0 := by unfold g2; exact ord_ecMul P hP β
  have hQord : r • (ecMul k2 (g2 P β)) = 0 := ord_ecMul _ hg2ord k2
  have h1 : ecMul a (ecMul k2 (g2 P β)) = ecMul b (ecMul k2 (g2 P β)) := by
    have := congrArg (fun x => x - ecMul z1 (ecMul k1 P)) hab
    simpa using this
  have h2 : ecMul (a - b) (ecMul k2 (g2 P β)) = 0 := by
    rw [ecMul_sub _ hQord, h1, sub_self]
  rw [← ecMul_mul (g2 P β) hg2ord] at h2
  unfold g2 at h2
  rw [← ecMul_mul P hP] at h2
  have h2' : ecMul ((a - b) * (k2 * β)) P = 0 := by
    convert h2 using 2
    ring
  have hzero : (a - b) * (k2 * β) = 0 := (ecMul_eq_zero_iff P hP hPne _).mp h2'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hk2β)

end CramerShoup
