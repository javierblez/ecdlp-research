import Mathlib

/-!
# T-2509 (R52.3): Shared-Secret Multi-Curve G6-Quotient Pollard-Rho & Exact CRT Recovery in Lean 4

Standalone Lean 4 + Mathlib formalization proving:
1. **Prime-Order Group & `G_6`-Automorphism Core**:
   - `ecMul` scalar arithmetic over any `[AddCommGroup G]` with `r • P = 0`, `P ≠ 0`,
   - `G_6` scalar multiplier group `{±1, ±lam, ±lam^2}` where `lam^2 + lam + 1 = 0` in `ZMod r`:
     every `G_6` multiplier is nonzero and invertible (`g6_unit_ne_zero`, `g6_unit_pow_six`),
   - Exact `G_6`-orbit collision recovery: any non-degenerate collision `[a1]P + [b1]Q = [a2]P + [b2]Q`
     with `Q = [n]P` and `b1 ≠ b2` recovers exact `n = (a1 - a2) * (b2 - b1)⁻¹` in `ZMod r`.
2. **Exact Pairwise & Triple Chinese Remainder Theorem (CRT) Reconstruction**:
   - Explicit `crt2` (`Nat.chineseRemainder`) for coprime moduli `r1, r2`:
     `crt2_mod_left`, `crt2_mod_right`, `crt2_lt_mul`, `crt2_unique`,
   - Explicit `crt3` for pairwise-coprime moduli `r1, r2, r3`:
     `crt3_mod_1`, `crt3_mod_2`, `crt3_mod_3`, `crt3_lt_mul`, `crt3_unique`.
3. **End-to-End Multi-Curve Shared-Secret ECDLP Recovery Theorems**:
   - `ec_crt2_shared_secret_recovery`: solving `n mod r1` on `E1` and `n mod r2` on `E2`
     uniquely recovers any shared secret `n < r1 * r2` and satisfies `[crt2]P1 = Q1 ∧ [crt2]P2 = Q2`,
   - `ec_crt3_shared_secret_recovery`: solving `n mod r_i` on three pairwise-coprime curves
     `(E1, E2, E3)` uniquely recovers any shared secret `n < r1 * r2 * r3` and satisfies
     `[crt3]P_i = Q_i` on all three curves simultaneously.

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace SharedSecretCRT

-- ============================================================================
-- Section 1: Prime-Order Elliptic Curve Group & G_6-Orbit Collision Recovery
-- ============================================================================

section GroupAndG6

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

/-- Natural-number scalar multiplication agrees with `ecMul (n : ZMod r)`. -/
theorem nsmul_eq_ecMul_natCast (P : G) (hord : r • P = 0) (n : ℕ) :
    n • P = ecMul (n : ZMod r) P := by
  unfold ecMul
  rw [ZMod.val_natCast, nsmul_mod_eq P hord n]

/-- Two natural numbers give the same point `n • P = m • P` iff `n ≡ m [MOD r]`. -/
theorem nsmul_eq_iff_modEq (P : G) (hord : r • P = 0) (hP : P ≠ 0) (n m : ℕ) :
    n • P = m • P ↔ n ≡ m [MOD r] := by
  rw [nsmul_eq_ecMul_natCast P hord n, nsmul_eq_ecMul_natCast P hord m]
  constructor
  · intro h
    have hcast : (n : ZMod r) = (m : ZMod r) := ecMul_injective P hord hP h
    exact (ZMod.natCast_eq_natCast_iff n m r).mp hcast
  · intro h
    have hcast : (n : ZMod r) = (m : ZMod r) := (ZMod.natCast_eq_natCast_iff n m r).mpr h
    rw [hcast]

/-- For a `j = 0` CM eigenvalue `lam : ZMod r` satisfying `lam^2 + lam + 1 = 0`, we have `lam^3 = 1`. -/
theorem g6_lam_cube_eq_one (lam : ZMod r) (hlam : lam ^ 2 + lam + 1 = 0) :
    lam ^ 3 = 1 := by
  have h : lam ^ 3 - 1 = (lam - 1) * (lam ^ 2 + lam + 1) := by ring
  rw [hlam, mul_zero] at h
  exact sub_eq_zero.mp h

/-- Every `G_6` orbit multiplier `u = sgn * lam^k` (`sgn ∈ {1, -1}`) satisfies `u^6 = 1` and `u ≠ 0`. -/
theorem g6_unit_pow_six_and_ne_zero (lam : ZMod r) (hlam : lam ^ 2 + lam + 1 = 0)
    (sgn : ZMod r) (hsgn : sgn = 1 ∨ sgn = -1) (k : ℕ) :
    (sgn * lam ^ k) ^ 6 = 1 ∧ sgn * lam ^ k ≠ 0 := by
  have hcube : lam ^ 3 = 1 := g6_lam_cube_eq_one lam hlam
  have hsq : sgn ^ 2 = 1 := by
    rcases hsgn with rfl | rfl <;> norm_num
  have hpow : (sgn * lam ^ k) ^ 6 = 1 := by
    calc (sgn * lam ^ k) ^ 6 = (sgn ^ 2) ^ 3 * ((lam ^ 3) ^ 2) ^ k := by ring
      _ = 1 ^ 3 * (1 ^ 2) ^ k := by rw [hsq, hcube]
      _ = 1 := by norm_num
  refine ⟨hpow, ?_⟩
  intro h0
  rw [h0] at hpow
  simp at hpow

/-- **G_6-Quotient Pollard-Rho Collision Recovery**:
    Given `Q = [n]P` and a canonicalized `G_6`-orbit collision
    `[u1]([a1]P + [b1]Q) = [u2]([a2]P + [b2]Q)` with `u1 * b1 ≠ u2 * b2`,
    exact discrete-log recovery gives `n = (u1 * a1 - u2 * a2) * (u2 * b2 - u1 * b1)⁻¹` in `ZMod r`. -/
theorem g6_orbit_collision_recovery (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (n a1 b1 a2 b2 u1 u2 : ZMod r)
    (hcoll : ecMul u1 (ecMul a1 P + ecMul b1 (ecMul n P)) =
             ecMul u2 (ecMul a2 P + ecMul b2 (ecMul n P)))
    (hdb : u2 * b2 - u1 * b1 ≠ 0) :
    n = (u1 * a1 - u2 * a2) * (u2 * b2 - u1 * b1)⁻¹ := by
  have hlin : ecMul (u1 * (a1 + b1 * n)) P = ecMul (u2 * (a2 + b2 * n)) P := by
    rw [ecMul_mul P hord u1, ecMul_add P hord, ecMul_mul P hord b1 n,
        ecMul_mul P hord u2, ecMul_add P hord, ecMul_mul P hord b2 n]
    exact hcoll
  have hsc := ecMul_injective P hord hP hlin
  have hrel : n * (u2 * b2 - u1 * b1) = u1 * a1 - u2 * a2 := by
    linear_combination -hsc
  calc n = n * (u2 * b2 - u1 * b1) * (u2 * b2 - u1 * b1)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hdb, mul_one]
    _ = (u1 * a1 - u2 * a2) * (u2 * b2 - u1 * b1)⁻¹ := by rw [hrel]

end GroupAndG6

-- ============================================================================
-- Section 2: Pairwise and Triple Exact Chinese Remainder Theorem (CRT)
-- ============================================================================

section ExactCRT

/-- Explicit 2-modulus CRT reconstruction returning the unique integer in `[0, r1 * r2)`. -/
def crt2 (r1 r2 a1 a2 : ℕ) (hcop : Nat.Coprime r1 r2) : ℕ :=
  (Nat.chineseRemainder hcop a1 a2).val % (r1 * r2)

theorem crt2_lt_mul (r1 r2 a1 a2 : ℕ) (hcop : Nat.Coprime r1 r2)
    (hr1 : 0 < r1) (hr2 : 0 < r2) :
    crt2 r1 r2 a1 a2 hcop < r1 * r2 :=
  Nat.mod_lt _ (Nat.mul_pos hr1 hr2)

theorem crt2_mod_left (r1 r2 a1 a2 : ℕ) (hcop : Nat.Coprime r1 r2) :
    crt2 r1 r2 a1 a2 hcop ≡ a1 [MOD r1] := by
  unfold crt2
  have h1 : (Nat.chineseRemainder hcop a1 a2).val % (r1 * r2) ≡
      (Nat.chineseRemainder hcop a1 a2).val [MOD r1] := by
    change ((Nat.chineseRemainder hcop a1 a2).val % (r1 * r2)) % r1 =
      (Nat.chineseRemainder hcop a1 a2).val % r1
    exact Nat.mod_mul_right_mod _ r1 r2
  exact h1.trans (Nat.chineseRemainder hcop a1 a2).property.1

theorem crt2_mod_right (r1 r2 a1 a2 : ℕ) (hcop : Nat.Coprime r1 r2) :
    crt2 r1 r2 a1 a2 hcop ≡ a2 [MOD r2] := by
  unfold crt2
  have h2 : (Nat.chineseRemainder hcop a1 a2).val % (r1 * r2) ≡
      (Nat.chineseRemainder hcop a1 a2).val [MOD r2] := by
    change ((Nat.chineseRemainder hcop a1 a2).val % (r1 * r2)) % r2 =
      (Nat.chineseRemainder hcop a1 a2).val % r2
    exact Nat.mod_mul_left_mod _ r1 r2
  exact h2.trans (Nat.chineseRemainder hcop a1 a2).property.2

/-- **Uniqueness of 2-Modulus CRT**:
    Any `n < r1 * r2` satisfying `n ≡ a1 [MOD r1]` and `n ≡ a2 [MOD r2]` equals `crt2`. -/
theorem crt2_unique (r1 r2 a1 a2 n : ℕ) (hcop : Nat.Coprime r1 r2)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hn : n < r1 * r2)
    (h1 : n ≡ a1 [MOD r1]) (h2 : n ≡ a2 [MOD r2]) :
    n = crt2 r1 r2 a1 a2 hcop := by
  have hc1 : n ≡ crt2 r1 r2 a1 a2 hcop [MOD r1] := h1.trans (crt2_mod_left r1 r2 a1 a2 hcop).symm
  have hc2 : n ≡ crt2 r1 r2 a1 a2 hcop [MOD r2] := h2.trans (crt2_mod_right r1 r2 a1 a2 hcop).symm
  have hprod : n ≡ crt2 r1 r2 a1 a2 hcop [MOD r1 * r2] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hc1, hc2⟩
  have hlt := crt2_lt_mul r1 r2 a1 a2 hcop hr1 hr2
  change n % (r1 * r2) = crt2 r1 r2 a1 a2 hcop % (r1 * r2) at hprod
  rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hlt] at hprod

/-- Explicit 3-modulus CRT reconstruction for pairwise-coprime `(r1, r2, r3)` returning
    the unique integer in `[0, r1 * r2 * r3)`. -/
def crt3 (r1 r2 r3 a1 a2 a3 : ℕ)
    (h12 : Nat.Coprime r1 r2) (h13 : Nat.Coprime r1 r3) (h23 : Nat.Coprime r2 r3) : ℕ :=
  crt2 (r1 * r2) r3 (crt2 r1 r2 a1 a2 h12) a3 (Nat.Coprime.mul_left h13 h23)

theorem crt3_lt_mul (r1 r2 r3 a1 a2 a3 : ℕ)
    (h12 : Nat.Coprime r1 r2) (h13 : Nat.Coprime r1 r3) (h23 : Nat.Coprime r2 r3)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) :
    crt3 r1 r2 r3 a1 a2 a3 h12 h13 h23 < r1 * r2 * r3 :=
  crt2_lt_mul (r1 * r2) r3 _ a3 (Nat.Coprime.mul_left h13 h23) (Nat.mul_pos hr1 hr2) hr3

theorem crt3_mod_1 (r1 r2 r3 a1 a2 a3 : ℕ)
    (h12 : Nat.Coprime r1 r2) (h13 : Nat.Coprime r1 r3) (h23 : Nat.Coprime r2 r3) :
    crt3 r1 r2 r3 a1 a2 a3 h12 h13 h23 ≡ a1 [MOD r1] := by
  unfold crt3
  have h12m := crt2_mod_left (r1 * r2) r3 (crt2 r1 r2 a1 a2 h12) a3 (Nat.Coprime.mul_left h13 h23)
  have hr1 : crt2 (r1 * r2) r3 (crt2 r1 r2 a1 a2 h12) a3 (Nat.Coprime.mul_left h13 h23) ≡
      crt2 r1 r2 a1 a2 h12 [MOD r1] :=
    Nat.ModEq.of_mul_right r2 h12m
  exact hr1.trans (crt2_mod_left r1 r2 a1 a2 h12)

theorem crt3_mod_2 (r1 r2 r3 a1 a2 a3 : ℕ)
    (h12 : Nat.Coprime r1 r2) (h13 : Nat.Coprime r1 r3) (h23 : Nat.Coprime r2 r3) :
    crt3 r1 r2 r3 a1 a2 a3 h12 h13 h23 ≡ a2 [MOD r2] := by
  unfold crt3
  have h12m := crt2_mod_left (r1 * r2) r3 (crt2 r1 r2 a1 a2 h12) a3 (Nat.Coprime.mul_left h13 h23)
  have hr2 : crt2 (r1 * r2) r3 (crt2 r1 r2 a1 a2 h12) a3 (Nat.Coprime.mul_left h13 h23) ≡
      crt2 r1 r2 a1 a2 h12 [MOD r2] :=
    Nat.ModEq.of_mul_left r1 h12m
  exact hr2.trans (crt2_mod_right r1 r2 a1 a2 h12)

theorem crt3_mod_3 (r1 r2 r3 a1 a2 a3 : ℕ)
    (h12 : Nat.Coprime r1 r2) (h13 : Nat.Coprime r1 r3) (h23 : Nat.Coprime r2 r3) :
    crt3 r1 r2 r3 a1 a2 a3 h12 h13 h23 ≡ a3 [MOD r3] := by
  unfold crt3
  exact crt2_mod_right (r1 * r2) r3 (crt2 r1 r2 a1 a2 h12) a3 (Nat.Coprime.mul_left h13 h23)

/-- **Uniqueness of 3-Modulus CRT**:
    Any `n < r1 * r2 * r3` matching `a1 mod r1`, `a2 mod r2`, and `a3 mod r3` equals `crt3`. -/
theorem crt3_unique (r1 r2 r3 a1 a2 a3 n : ℕ)
    (h12 : Nat.Coprime r1 r2) (h13 : Nat.Coprime r1 r3) (h23 : Nat.Coprime r2 r3)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) (hn : n < r1 * r2 * r3)
    (h1 : n ≡ a1 [MOD r1]) (h2 : n ≡ a2 [MOD r2]) (h3 : n ≡ a3 [MOD r3]) :
    n = crt3 r1 r2 r3 a1 a2 a3 h12 h13 h23 := by
  have hc12 : n ≡ crt2 r1 r2 a1 a2 h12 [MOD r1 * r2] :=
    (Nat.modEq_and_modEq_iff_modEq_mul h12).mp
      ⟨h1.trans (crt2_mod_left r1 r2 a1 a2 h12).symm,
       h2.trans (crt2_mod_right r1 r2 a1 a2 h12).symm⟩
  exact crt2_unique (r1 * r2) r3 (crt2 r1 r2 a1 a2 h12) a3 n
    (Nat.Coprime.mul_left h13 h23) (Nat.mul_pos hr1 hr2) hr3 hn hc12 h3

end ExactCRT

-- ============================================================================
-- Section 3: End-to-End Multi-Curve Shared-Secret ECDLP Recovery Theorems
-- ============================================================================

section MultiCurveRecovery

/-- **2-Curve Shared-Secret ECDLP CRT Recovery Theorem**:
    Given two prime-order elliptic curves `G1, G2` of coprime orders `r1, r2` with shared secret
    `n < r1 * r2` (`Q1 = n • P1`, `Q2 = n • P2`), if blind per-curve solvers return `a1, a2`
    verifying `a1 • P1 = Q1` and `a2 • P2 = Q2`, then `crt2` recovers exact `n` and satisfies
    `crt2 • P1 = Q1 ∧ crt2 • P2 = Q2`. -/
theorem ec_crt2_shared_secret_recovery
    {r1 r2 : ℕ} [Fact r1.Prime] [Fact r2.Prime]
    {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    (P1 : G1) (hord1 : r1 • P1 = 0) (hP1 : P1 ≠ 0)
    (P2 : G2) (hord2 : r2 • P2 = 0) (hP2 : P2 ≠ 0)
    (hcop : Nat.Coprime r1 r2)
    (n a1 a2 : ℕ) (hn : n < r1 * r2)
    (ha1 : a1 • P1 = n • P1) (ha2 : a2 • P2 = n • P2) :
    let nRec := crt2 r1 r2 a1 a2 hcop
    nRec = n ∧ nRec • P1 = n • P1 ∧ nRec • P2 = n • P2 := by
  have hm1 : n ≡ a1 [MOD r1] := (nsmul_eq_iff_modEq P1 hord1 hP1 a1 n).mp ha1 |>.symm
  have hm2 : n ≡ a2 [MOD r2] := (nsmul_eq_iff_modEq P2 hord2 hP2 a2 n).mp ha2 |>.symm
  have heq : n = crt2 r1 r2 a1 a2 hcop :=
    crt2_unique r1 r2 a1 a2 n hcop (Fact.out : r1.Prime).pos (Fact.out : r2.Prime).pos hn hm1 hm2
  refine ⟨heq.symm, ?_, ?_⟩
  · rw [heq.symm]
  · rw [heq.symm]

/-- **3-Curve Shared-Secret ECDLP CRT Recovery Theorem**:
    Given three prime-order elliptic curves `G1, G2, G3` of pairwise-coprime orders `r1, r2, r3`
    with shared secret `n < r1 * r2 * r3` (`Q_i = n • P_i`), if blind per-curve solvers return
    `a1, a2, a3` verifying `a_i • P_i = Q_i` on each curve, then `crt3` recovers exact `n` and
    satisfies `crt3 • P_i = Q_i` on all three curves simultaneously! -/
theorem ec_crt3_shared_secret_recovery
    {r1 r2 r3 : ℕ} [Fact r1.Prime] [Fact r2.Prime] [Fact r3.Prime]
    {G1 G2 G3 : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup G3]
    (P1 : G1) (hord1 : r1 • P1 = 0) (hP1 : P1 ≠ 0)
    (P2 : G2) (hord2 : r2 • P2 = 0) (hP2 : P2 ≠ 0)
    (P3 : G3) (hord3 : r3 • P3 = 0) (hP3 : P3 ≠ 0)
    (h12 : Nat.Coprime r1 r2) (h13 : Nat.Coprime r1 r3) (h23 : Nat.Coprime r2 r3)
    (n a1 a2 a3 : ℕ) (hn : n < r1 * r2 * r3)
    (ha1 : a1 • P1 = n • P1) (ha2 : a2 • P2 = n • P2) (ha3 : a3 • P3 = n • P3) :
    let nRec := crt3 r1 r2 r3 a1 a2 a3 h12 h13 h23
    nRec = n ∧ nRec • P1 = n • P1 ∧ nRec • P2 = n • P2 ∧ nRec • P3 = n • P3 := by
  have hm1 : n ≡ a1 [MOD r1] := (nsmul_eq_iff_modEq P1 hord1 hP1 a1 n).mp ha1 |>.symm
  have hm2 : n ≡ a2 [MOD r2] := (nsmul_eq_iff_modEq P2 hord2 hP2 a2 n).mp ha2 |>.symm
  have hm3 : n ≡ a3 [MOD r3] := (nsmul_eq_iff_modEq P3 hord3 hP3 a3 n).mp ha3 |>.symm
  have heq : n = crt3 r1 r2 r3 a1 a2 a3 h12 h13 h23 :=
    crt3_unique r1 r2 r3 a1 a2 a3 n h12 h13 h23
      (Fact.out : r1.Prime).pos (Fact.out : r2.Prime).pos (Fact.out : r3.Prime).pos
      hn hm1 hm2 hm3
  refine ⟨heq.symm, ?_, ?_, ?_⟩
  · rw [heq.symm]
  · rw [heq.symm]
  · rw [heq.symm]

end MultiCurveRecovery

end SharedSecretCRT
