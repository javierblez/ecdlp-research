import Mathlib

/-!
# Proth (1878) & Pépin (1877) Primality Theorems +
# Montgomery Ladder (1987) & Shamir's Trick (1985) Scalar-Multiplication Invariants in Lean 4 + Mathlib

Self-contained machine-checked formalization of two classical number-theoretic primality
theorems and two constant-time/multi-scalar elliptic-curve multiplication algorithms:

1. **Proth (1878) & Pépin (1877) Primality Theorems**:
   - **Full Proth Primality Theorem (`proth_primality_theorem`)**:
     for `n = k * 2^m + 1` with `Odd k`, `k < 2^m`, `1 ≤ m`, if there exists `a : ZMod n`
     satisfying `a ^ (k * 2^(m - 1)) = -1`, then **`Nat.Prime n`**!
   - **Full Pépin Fermat-Number Sufficiency Theorem (`pepin_fermat_primality_theorem`)**:
     for any `t ≥ 1` and Fermat number `F_t = 2^(2^t) + 1`, if `(3 : ZMod F_t) ^ (2^(2^t - 1)) = -1`,
     then **`Nat.Prime (2 ^ (2 ^ t) + 1)`**!

2. **Montgomery Ladder (1987) & Straus-Shamir Simultaneous Scalar Multiplication (1985)**:
   - **Montgomery Ladder Constant-Difference & Exactness Theorem (`montgomery_ladder_exact`)**:
     over ANY `[AddCommGroup G]`, for ANY MSB-first bit list `bits : List Bool`, the Montgomery
     ladder `(R0, R1) ↦ if b then (R0 + R1, 2 • R1) else (2 • R0, R0 + R1)` initialized at `(0, P)`
     maintains `R1 - R0 = P` and terminates at EXACTLY **`(bitsToNat bits • P, (bitsToNat bits + 1) • P)`**!
   - **Shamir's Trick Exact Simultaneous Double-Scalar Multiplication (`shamir_trick_exact`)**:
     over ANY `[AddCommGroup G]`, scanning bit pairs `pairs : List (Bool × Bool)` with one doubling
     and at most one lookup addition (`0`, `P1`, `P2`, or `P1 + P2`) per bit computes EXACTLY
     **`(bitsToNat (pairs.map Prod.fst)) • P1 + (bitsToNat (pairs.map Prod.snd)) • P2`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace ProthPepinLadder

/-! ### Section 1: Proth (1878) & Pépin (1877) Primality Theorems -/

private lemma pow_two_dvd_of_dvd_mul_odd {d k m : ℕ}
    (hdvd : d ∣ k * 2 ^ m) (hndvd : ¬ d ∣ k * 2 ^ (m - 1)) :
    2 ^ m ∣ d := by
  have h2dvd : Nat.gcd d (2 ^ m) ∣ 2 ^ m := Nat.gcd_dvd_right d (2 ^ m)
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp h2dvd with ⟨j, hjle, hj⟩
  by_cases hjm : j = m
  · rw [hjm] at hj
    rw [← hj]
    exact Nat.gcd_dvd_left d (2 ^ m)
  · exfalso
    apply hndvd
    have hj_dvd_d : 2 ^ j ∣ d := by rw [← hj]; exact Nat.gcd_dvd_left d (2 ^ m)
    set q := d / 2 ^ j
    have hd_eq : 2 ^ j * q = d := Nat.mul_div_cancel' hj_dvd_d
    have hq_not_even : ¬ 2 ∣ q := by
      intro h2q
      have h1 : 2 ^ (j + 1) ∣ d := by
        rw [← hd_eq, pow_succ]
        exact mul_dvd_mul_left (2 ^ j) h2q
      have h2 : 2 ^ (j + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
      have h3 : 2 ^ (j + 1) ∣ 2 ^ j := by
        rw [← hj]
        exact Nat.dvd_gcd h1 h2
      have hle : 2 ^ (j + 1) ≤ 2 ^ j := Nat.le_of_dvd (by positivity) h3
      have hpos : 0 < 2 ^ j := by positivity
      have hlt : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ]; omega
      omega
    have hq_cop : Nat.Coprime q (2 ^ m) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hq_not_even).symm.pow_right m
    have hq_dvd_mul : q ∣ k * 2 ^ m := dvd_trans (⟨2 ^ j, by rw [mul_comm, hd_eq]⟩ : q ∣ d) hdvd
    have hq_dvd_k : q ∣ k := hq_cop.dvd_of_dvd_mul_right hq_dvd_mul
    have h2j_dvd : 2 ^ j ∣ 2 ^ (m - 1) := Nat.pow_dvd_pow 2 (by omega)
    rw [← hd_eq, mul_comm]
    exact mul_dvd_mul hq_dvd_k h2j_dvd

/-- **Proth's Primality Theorem (1878)**:
    let `n = k * 2 ^ m + 1` with `Odd k`, `k < 2 ^ m`, and `1 ≤ m`.
    If there exists `a : ZMod n` satisfying **`a ^ (k * 2 ^ (m - 1)) = -1`**,
    then **`Nat.Prime n`**! -/
theorem proth_primality_theorem (n k m : ℕ) (hn : n = k * 2 ^ m + 1)
    (hk : Odd k) (hlt : k < 2 ^ m) (hm : 1 ≤ m)
    (a : ZMod n) (hproth : a ^ (k * 2 ^ (m - 1)) = -1) :
    Nat.Prime n := by
  have hkpos : 1 ≤ k := by rcases hk with ⟨t, rfl⟩; omega
  have h2m_ge2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hn_ge3 : 3 ≤ n := by nlinarith
  have hn_ne1 : n ≠ 1 := by omega
  have hprime_bound : ∀ p : ℕ, Nat.Prime p → p ∣ n → 2 ^ m < p := by
    intro p hp hdvd
    have : Fact p.Prime := ⟨hp⟩
    have hp_odd : p ≠ 2 := by
      intro hp2
      subst hp2
      have h2dvd_k2m : 2 ∣ k * 2 ^ m :=
        dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) k
      rw [hn] at hdvd
      have h2dvd1 : 2 ∣ 1 := (Nat.dvd_add_right h2dvd_k2m).mp hdvd
      omega
    have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
      intro hEq
      have h2zero : (2 : ZMod p) = 0 := by
        calc (2 : ZMod p) = 1 + 1 := by norm_num
          _ = 1 + (-1) := by rw [hEq]
          _ = 0 := by ring
      have hpdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2zero)
      have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by omega) hpdvd2
      have := hp.two_le
      omega
    let b : ZMod p := ZMod.castHom hdvd (ZMod p) a
    have hb_half : b ^ (k * 2 ^ (m - 1)) = -1 := by
      change (ZMod.castHom hdvd (ZMod p) a) ^ (k * 2 ^ (m - 1)) = -1
      rw [← map_pow, hproth, map_neg, map_one]
    have hb_full : b ^ (k * 2 ^ m) = 1 := by
      have hexp : k * 2 ^ m = (k * 2 ^ (m - 1)) * 2 := by
        have h2 : 2 ^ m = 2 ^ (m - 1) * 2 := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        rw [h2, mul_assoc]
      rw [hexp, pow_mul, hb_half]
      ring
    have hb_ne0 : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_pow (by positivity)] at hb_full
      exact zero_ne_one hb_full
    have hord_dvd : orderOf b ∣ k * 2 ^ m := orderOf_dvd_of_pow_eq_one hb_full
    have hord_ndvd : ¬ orderOf b ∣ k * 2 ^ (m - 1) := by
      intro hd
      have h1 : b ^ (k * 2 ^ (m - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
      rw [hb_half] at h1
      exact hneg1_ne1 h1
    have h2m_dvd_ord : 2 ^ m ∣ orderOf b :=
      pow_two_dvd_of_dvd_mul_odd hord_dvd hord_ndvd
    have hord_dvd_pm1 : orderOf b ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb_ne0)
    have h2m_dvd_pm1 : 2 ^ m ∣ p - 1 := dvd_trans h2m_dvd_ord hord_dvd_pm1
    have hpm1_pos : 0 < p - 1 := by have := hp.two_le; omega
    have h2m_le_pm1 : 2 ^ m ≤ p - 1 := Nat.le_of_dvd hpm1_pos h2m_dvd_pm1
    omega
  by_contra hnotp
  set p := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hn_ne1
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnotp
  have hp_gt : 2 ^ m < p := hprime_bound p hp hp_dvd
  have h2m_sq_gt : n < (2 ^ m + 1) ^ 2 := by nlinarith
  have hp_ge : 2 ^ m + 1 ≤ p := hp_gt
  nlinarith

/-- **Pépin's Fermat-Number Primality Theorem (1877)**:
    for any `t ≥ 1`, let `F_t = 2 ^ (2 ^ t) + 1`.
    If `(3 : ZMod F_t) ^ (2 ^ (2 ^ t - 1)) = -1`, then **`Nat.Prime (2 ^ (2 ^ t) + 1)`**! -/
theorem pepin_fermat_primality_theorem (t : ℕ) (ht : 1 ≤ t)
    (hpepin : (3 : ZMod (2 ^ (2 ^ t) + 1)) ^ (2 ^ (2 ^ t - 1)) = -1) :
    Nat.Prime (2 ^ (2 ^ t) + 1) := by
  have hm : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
  have hlt : 1 < 2 ^ (2 ^ t) := by
    have h2t : 2 ≤ 2 ^ t := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ t) := Nat.pow_le_pow_right (by omega) hm
  refine proth_primality_theorem (2 ^ (2 ^ t) + 1) 1 (2 ^ t) (by ring) ⟨0, rfl⟩ hlt hm 3 ?_
  simpa [one_mul] using hpepin

/-! ### Section 2: Montgomery Ladder (1987) & Shamir's Trick (1985) -/

/-- MSB-first binary value of a bit list `bits : List Bool` with initial accumulator `acc`. -/
def bitsAcc : ℕ → List Bool → ℕ
  | acc, [] => acc
  | acc, b :: bs => bitsAcc (2 * acc + if b then 1 else 0) bs

/-- MSB-first binary value of `bits : List Bool`. -/
def bitsToNat (bits : List Bool) : ℕ :=
  bitsAcc 0 bits

/-- One Montgomery ladder step on `(R0, R1)` driven by bit `b : Bool`. -/
def montStep {G : Type*} [AddCommGroup G] (b : Bool) (st : G × G) : G × G :=
  if b then (st.1 + st.2, st.2 + st.2) else (st.1 + st.1, st.1 + st.2)

/-- Iterative Montgomery ladder over MSB-first bit list `bits : List Bool`. -/
def montLoop {G : Type*} [AddCommGroup G] : List Bool → G × G → G × G
  | [], st => st
  | b :: bs, st => montLoop bs (montStep b st)

/-- **Montgomery Ladder Single-Step Invariant**:
    from `(k • P, (k + 1) • P)`, one ladder step with bit `b` lands at
    `((2 * k + bit b) • P, (2 * k + bit b + 1) • P)` preserving `R1 - R0 = P`! -/
theorem montgomery_ladder_step_invariant {G : Type*} [AddCommGroup G]
    (P : G) (k : ℕ) (b : Bool) :
    let k' := 2 * k + if b then 1 else 0
    montStep b (k • P, (k + 1) • P) = (k' • P, (k' + 1) • P) := by
  intro k'
  dsimp only [k']
  cases b <;> unfold montStep <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · ext <;> dsimp only
    · rw [← add_nsmul]; congr 1; omega
    · rw [← add_nsmul]; congr 1; omega
  · ext <;> dsimp only
    · rw [← add_nsmul]; congr 1; omega
    · rw [← add_nsmul]; congr 1; omega

private lemma montLoop_invariant {G : Type*} [AddCommGroup G] (P : G) :
    ∀ (bs : List Bool) (k : ℕ),
      montLoop bs (k • P, (k + 1) • P) = (bitsAcc k bs • P, (bitsAcc k bs + 1) • P)
  | [], _ => rfl
  | b :: bs, k => by
      simp only [montLoop, bitsAcc]
      rw [montgomery_ladder_step_invariant P k b]
      exact montLoop_invariant P bs (2 * k + if b then 1 else 0)

/-- **Montgomery Ladder (1987) Exact Scalar-Multiplication & Difference Invariant**:
    initialized at `(0, P)`, scanning any MSB-first bit list `bits : List Bool` produces
    EXACTLY `(bitsToNat bits • P, (bitsToNat bits + 1) • P)` with constant difference `R1 - R0 = P`! -/
theorem montgomery_ladder_exact {G : Type*} [AddCommGroup G]
    (P : G) (bits : List Bool) :
    let res := montLoop bits (0, P)
    res = (bitsToNat bits • P, (bitsToNat bits + 1) • P) ∧ res.2 - res.1 = P := by
  have hinit : ((0 : G), P) = ((0 : ℕ) • P, (0 + 1) • P) := by simp
  have h := montLoop_invariant P bits 0
  rw [← hinit] at h
  refine ⟨h, ?_⟩
  rw [h]
  dsimp only
  rw [add_nsmul, one_nsmul, add_sub_cancel_left]

/-- One Straus-Shamir simultaneous double-scalar multiplication step using precomputed `P1 + P2`. -/
def shamirStep {G : Type*} [AddCommGroup G] (P1 P2 : G) (bp : Bool × Bool) (Q : G) : G :=
  let Q2 := Q + Q
  match bp with
  | (false, false) => Q2
  | (true, false) => Q2 + P1
  | (false, true) => Q2 + P2
  | (true, true) => Q2 + (P1 + P2)

/-- Iterative Shamir's trick over MSB-first bit pairs `pairs : List (Bool × Bool)`. -/
def shamirLoop {G : Type*} [AddCommGroup G] (P1 P2 : G) : List (Bool × Bool) → G → G
  | [], Q => Q
  | bp :: rest, Q => shamirLoop P1 P2 rest (shamirStep P1 P2 bp Q)

private lemma shamirLoop_invariant {G : Type*} [AddCommGroup G] (P1 P2 : G) :
    ∀ (ps : List (Bool × Bool)) (k1 k2 : ℕ),
      shamirLoop P1 P2 ps (k1 • P1 + k2 • P2) =
        bitsAcc k1 (ps.map Prod.fst) • P1 + bitsAcc k2 (ps.map Prod.snd) • P2
  | [], _, _ => rfl
  | (b1, b2) :: rest, k1, k2 => by
      simp only [shamirLoop, List.map_cons, bitsAcc]
      have hstep : shamirStep P1 P2 (b1, b2) (k1 • P1 + k2 • P2) =
          (2 * k1 + if b1 then 1 else 0) • P1 + (2 * k2 + if b2 then 1 else 0) • P2 := by
        cases b1 <;> cases b2 <;> unfold shamirStep <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [show 2 * k1 + 0 = k1 + k1 by omega, show 2 * k2 + 0 = k2 + k2 by omega,
              add_nsmul, add_nsmul]
          abel
        · rw [show 2 * k1 + 0 = k1 + k1 by omega, show 2 * k2 + 1 = k2 + k2 + 1 by omega,
              add_nsmul, add_nsmul, add_nsmul, one_nsmul]
          abel
        · rw [show 2 * k1 + 1 = k1 + k1 + 1 by omega, show 2 * k2 + 0 = k2 + k2 by omega,
              add_nsmul, add_nsmul, add_nsmul, one_nsmul]
          abel
        · rw [show 2 * k1 + 1 = k1 + k1 + 1 by omega, show 2 * k2 + 1 = k2 + k2 + 1 by omega,
              add_nsmul, add_nsmul, add_nsmul, add_nsmul, one_nsmul, one_nsmul]
          abel
      rw [hstep]
      exact shamirLoop_invariant P1 P2 rest
        (2 * k1 + if b1 then 1 else 0) (2 * k2 + if b2 then 1 else 0)

/-- **Shamir's Trick (1985) Exact Simultaneous Double-Scalar Multiplication**:
    initialized at `0 : G`, scanning any MSB-first list of bit pairs `pairs : List (Bool × Bool)`
    with one doubling and at most one precomputed addition per step computes EXACTLY
    **`(bitsToNat (pairs.map Prod.fst)) • P1 + (bitsToNat (pairs.map Prod.snd)) • P2`**! -/
theorem shamir_trick_exact {G : Type*} [AddCommGroup G]
    (P1 P2 : G) (pairs : List (Bool × Bool)) :
    shamirLoop P1 P2 pairs 0 =
      bitsToNat (pairs.map Prod.fst) • P1 + bitsToNat (pairs.map Prod.snd) • P2 := by
  have h := shamirLoop_invariant P1 P2 pairs 0 0
  simpa [bitsToNat] using h

end ProthPepinLadder
