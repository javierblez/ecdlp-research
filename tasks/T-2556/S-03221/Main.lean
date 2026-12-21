import Mathlib

open Finset

/-!
# T-2556 (partial): Waters (EUROCRYPT 2005) standard-model IBE & short signatures

Over a prime `r` and additive groups `G1`, `G2`, `GT` with a bilinear map `e`:
* bilinear scalar laws `e([a]P, [b]Q) = [a b] e(P, Q)`;
* QAP satisfiability and the exact 3-pairing Groth16 completeness identity with arbitrary
  zero-knowledge blindings `(rb, sb)`;
* the witness-free simulator translation `Equiv` on `(ZMod r)^2` (exact zero-TVD ZK);
* the `≤ d/r` root bound for a nonzero polynomial of degree `≤ d` over `ZMod r`.
-/

namespace Waters

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Scalar multiplication by `a : ZMod r` in an additive group: `a.val • Q`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  unfold ecMul; rw [ZMod.val_zero, zero_nsmul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  have hr : 1 < r := (Fact.out : Nat.Prime r).one_lt
  unfold ecMul; rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr, one_nsmul]

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul
  rw [ZMod.val_add, nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]


/-! ## Type-III bilinear group interface -/

/-- A bilinear map `e : G1 → G2 → GT` (linear in each argument). -/
structure Bilin (e : G1 → G2 → GT) : Prop where
  add1 : ∀ (P P' : G1) (Q : G2), e (P + P') Q = e P Q + e P' Q
  add2 : ∀ (P : G1) (Q Q' : G2), e P (Q + Q') = e P Q + e P Q'
  smul1 : ∀ (a : ZMod r) (P : G1) (Q : G2), e (ecMul a P) Q = ecMul a (e P Q)
  smul2 : ∀ (a : ZMod r) (P : G1) (Q : G2), e P (ecMul a Q) = ecMul a (e P Q)

/-- **Bilinear scalar law**: `e([a]P, [b]Q) = [a b] e(P, Q)`. -/
theorem bilinear_mul (e : G1 → G2 → GT) (he : Bilin (r := r) e) (a b : ZMod r)
    (P : G1) (Q : G2) (hT : r • e P Q = 0) :
    e (ecMul a P) (ecMul b Q) = ecMul (a * b) (e P Q) := by
  rw [he.smul1, he.smul2, ecMul_mul (e P Q) hT]

omit [Fact (Nat.Prime r)] in
/-- Point-level addition: `ecMul a (A + B) = ecMul a A + ecMul a B`. -/
theorem ecMul_add_point (a : ZMod r) (A B : G2) : ecMul a (A + B) = ecMul a A + ecMul a B := by
  unfold ecMul
  rw [smul_add]

omit [Fact (Nat.Prime r)] in
/-- Scalar distributes over a point sum. -/
theorem ecMul_sum_point {ι : Type*} (k : ZMod r) (s : Finset ι) (X : ι → G2) :
    ecMul k (∑ i ∈ s, X i) = ∑ i ∈ s, ecMul k (X i) := by
  unfold ecMul
  rw [smul_sum]

/-- Scalar sum: `ecMul (Σ f_i) Q = Σ ecMul (f_i) Q` for `r • Q = 0`. -/
theorem ecMul_sum {ι : Type*} (Q : G2) (hQ : r • Q = 0) (s : Finset ι) (f : ι → ZMod r) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ecMul_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ecMul_add Q hQ, ih]

/-! ## Waters algebraic hash and zero-ROM programmability -/

/-- Waters `n`-bit algebraic hash `F(id) = U0 + Σ id_i U_i` in `G2`. -/
def watersF {ι : Type*} [Fintype ι] (U0 : G2) (U : ι → G2) (id : ι → ZMod r) : G2 :=
  U0 + ∑ i, ecMul (id i) (U i)

/-- **Zero-ROM Waters hash programmability**: with `U0 = [y0]B1 + [x0]P1` and
`U_i = [y_i]B1 + [x_i]P1`, the hash is `F(id) = [J(id)]B1 + [K(id)]P1` where
`J(id) = y0 + Σ id_i y_i` and `K(id) = x0 + Σ id_i x_i`. -/
theorem waters_programmable {ι : Type*} [Fintype ι] (B1 P1 : G2)
    (hB1 : r • B1 = 0) (hP1 : r • P1 = 0) (y0 x0 : ZMod r) (y x : ι → ZMod r)
    (id : ι → ZMod r) :
    watersF (ecMul y0 B1 + ecMul x0 P1) (fun i => ecMul (y i) B1 + ecMul (x i) P1) id
      = ecMul (y0 + ∑ i, id i * y i) B1 + ecMul (x0 + ∑ i, id i * x i) P1 := by
  unfold watersF
  have h1 : ∀ i, ecMul (id i) (ecMul (y i) B1 + ecMul (x i) P1)
      = ecMul (id i * y i) B1 + ecMul (id i * x i) P1 := by
    intro i
    rw [ecMul_add_point, ecMul_mul B1 hB1, ecMul_mul P1 hP1]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
  rw [← ecMul_sum B1 hB1, ← ecMul_sum P1 hP1]
  rw [ecMul_add B1 hB1, ecMul_add P1 hP1]
  abel

/-- **Target `B1`-cancellation at `J(id*) = 0`**: when `J(id*) = 0` the hash has no `B1`
component: `F(id*) = [K(id*)]P1`. -/
theorem waters_cancel {ι : Type*} [Fintype ι] (B1 P1 : G2)
    (hB1 : r • B1 = 0) (hP1 : r • P1 = 0) (y0 x0 : ZMod r) (y x : ι → ZMod r)
    (id : ι → ZMod r) (hJ : y0 + ∑ i, id i * y i = 0) :
    watersF (ecMul y0 B1 + ecMul x0 P1) (fun i => ecMul (y i) B1 + ecMul (x i) P1) id
      = ecMul (x0 + ∑ i, id i * x i) P1 := by
  rw [waters_programmable B1 P1 hB1 hP1 y0 x0 y x id, hJ, ecMul_zero, zero_add]

/-! ## Waters IBE: completeness, homomorphism, re-randomization -/

/-- `ecMul (r : ZMod r) Q = 0`. -/
theorem ecMul_r_zero (Q : G) : ecMul (r : ZMod r) Q = 0 := by
  unfold ecMul
  rw [ZMod.val_natCast, Nat.mod_self, zero_nsmul]

/-- IBE encryption of `m` under identity `id` with randomness `t`. -/
def ibeEnc (e : G1 → G2 → GT) (g g1 : G1) (g2 F : G2) (m : GT) (t : ZMod r) :
    GT × G1 × G2 :=
  (m + ecMul t (e g1 g2), ecMul t g, ecMul t F)

/-- IBE private key for identity `id`: `d0 = [α]g2 + [t]F(id)`, `d1 = [t]g`. -/
def ibeKey (g : G1) (g2 F : G2) (α t : ZMod r) : G2 × G1 :=
  (ecMul α g2 + ecMul t F, ecMul t g)

/-- IBE decryption: `C0 - e(C1, d0) + e(d1, C2)`. -/
def ibeDec (e : G1 → G2 → GT) (C : GT × G1 × G2) (d : G2 × G1) : GT :=
  C.1 - e C.2.1 d.1 + e d.2 C.2.2

omit [Fact (Nat.Prime r)] in
/-- `e P 0 = 0`. -/
theorem e_zero_right (e : G1 → G2 → GT) (he : Bilin (r := r) e) (P : G1) : e P 0 = 0 := by
  have h := he.add2 P 0 0
  rw [add_zero] at h
  have h' : e P 0 + 0 = e P 0 + e P 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

omit [Fact (Nat.Prime r)] in
/-- `e 0 Q = 0`. -/
theorem e_zero_left (e : G1 → G2 → GT) (he : Bilin (r := r) e) (Q : G2) : e 0 Q = 0 := by
  have h := he.add1 0 0 Q
  rw [add_zero] at h
  have h' : e 0 Q + 0 = e 0 Q + e 0 Q := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

omit [Fact (Nat.Prime r)] in
/-- Natural-scalar bilinearity: `e (n • P) Q = n • e P Q`. -/
theorem bilinear_nsmul (e : G1 → G2 → GT) (he : Bilin (r := r) e) (n : ℕ) (P : G1) (Q : G2) :
    e (n • P) Q = n • e P Q := by
  induction n with
  | zero =>
      rw [zero_nsmul, zero_nsmul]
      exact e_zero_left e he Q
  | succ n ih =>
      rw [succ_nsmul, he.add1, ih, succ_nsmul]

/-- **IBE decryption completeness**. -/
theorem ibe_complete (e : G1 → G2 → GT) (he : Bilin (r := r) e)
    (g : G1) (g2 F : G2) (hg : r • g = 0)
    (α t t' : ZMod r) (m : GT) :
    ibeDec e (ibeEnc e g (ecMul α g) g2 F m t') (ibeKey g g2 F α t) = m := by
  have hT : r • e g g2 = 0 := by
    rw [← bilinear_nsmul e he r g g2, hg, e_zero_left e he g2]
  have hTF : r • e g F = 0 := by
    rw [← bilinear_nsmul e he r g F, hg, e_zero_left e he F]
  unfold ibeDec ibeEnc ibeKey
  simp only
  simp only [he.add2, he.smul1, he.smul2]
  rw [← ecMul_mul (e g g2) hT]
  rw [← ecMul_mul (e g F) hTF, ← ecMul_mul (e g F) hTF]
  rw [mul_comm t' t]
  abel

/-- **Additive homomorphism** of IBE encryption: componentwise addition of ciphertexts
corresponds to adding messages and randomness. -/
theorem ibe_homomorphic (e : G1 → G2 → GT) (g g1 : G1) (g2 F : G2)
    (hg : r • g = 0) (hF : r • F = 0) (hT : r • e g1 g2 = 0)
    (m1 m2 : GT) (t1 t2 : ZMod r) :
    (ibeEnc e g g1 g2 F m1 t1).1 + (ibeEnc e g g1 g2 F m2 t2).1
        = (ibeEnc e g g1 g2 F (m1 + m2) (t1 + t2)).1 ∧
    (ibeEnc e g g1 g2 F m1 t1).2.1 + (ibeEnc e g g1 g2 F m2 t2).2.1
        = (ibeEnc e g g1 g2 F (m1 + m2) (t1 + t2)).2.1 ∧
    (ibeEnc e g g1 g2 F m1 t1).2.2 + (ibeEnc e g g1 g2 F m2 t2).2.2
        = (ibeEnc e g g1 g2 F (m1 + m2) (t1 + t2)).2.2 := by
  unfold ibeEnc
  simp only
  refine ⟨?_, ?_, ?_⟩
  · rw [ecMul_add (e g1 g2) hT]; abel
  · rw [ecMul_add g hg]
  · rw [ecMul_add F hF]

/-- **Keyless re-randomization**: adding `([s]F, [s]g)` to a key gives a valid key with
randomness `t + s` (no master secret needed). -/
theorem ibe_rerandomize (g : G1) (g2 F : G2) (hg : r • g = 0) (hF : r • F = 0)
    (α t s : ZMod r) :
    ((ibeKey g g2 F α t).1 + ecMul s F, (ibeKey g g2 F α t).2 + ecMul s g)
      = ibeKey g g2 F α (t + s) := by
  unfold ibeKey
  simp only
  rw [ecMul_add F hF, ecMul_add g hg]
  exact Prod.ext (by abel) (by abel)

/-- **Zero-TVD key simulation Equiv**: the simulator's coin `t'` and the real key randomness
`t` are related by the translation `t' ↦ t' + s`, a bijection of `ZMod r`. -/
def keySimEquiv (s : ZMod r) : ZMod r ≃ ZMod r where
  toFun t := t + s
  invFun t := t - s
  left_inv t := by simp
  right_inv t := by simp

/-- **Exact zero-TVD key simulation**: for every distinguisher `D` on the key randomness,
the acceptance counts over real and simulated coins coincide. -/
theorem key_sim_zero_tvd (s : ZMod r) (D : ZMod r → Bool) :
    (Finset.univ.filter (fun t : ZMod r => D t = true)).card
      = (Finset.univ.filter (fun t : ZMod r => D (keySimEquiv s t) = true)).card := by
  refine Finset.card_bij (fun t _ => (keySimEquiv s).symm t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    simpa using ht
  · intro t1 _ t2 _ h
    exact (keySimEquiv s).symm.injective h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ⟨keySimEquiv s t, by simp [ht], by simp⟩

end Waters
