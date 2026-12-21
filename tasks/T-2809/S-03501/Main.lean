import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Dickson Polynomials D_n(x, a) over Commutative Rings (T-2809, D-10)

Standalone Lean 4 + Mathlib formalization of Dickson polynomials of the first kind
`D_0(x, a) = 2`, `D_1(x, a) = x`, `D_{n+2}(x, a) = x * D_{n+1}(x, a) - a * D_n(x, a)`:

1. Exact Waring functional equation `D_n(u + v, u * v) = u^n + v^n` over any `CommRing`.
2. Parity symmetry `D_n(-x, a) = (-1)^n * D_n(x, a)`, `a = 0` monomial collapse `D_n(x, 0) = x^n`
   for `n ≥ 1`, and Chebyshev specialization `D_n(2 * x, 1) = 2 * T_n(x)`.
3. Exact polynomial version `dicksonPoly n a : R[X]`, monicity and exact degree `natDegree = n`
   for all `n ≥ 1`.
4. Exact composition semigroup identity `D_{m * n}(x, a) = D_m(D_n(x, a), a^n)` over any `CommRing`
   (proved directly via the generic Waring identity in `R[U, V]` or induction using ring homs!).
5. Finite-field permutation criterion (Nöbauer 1954): for `a ≠ 0` in `F_q` with
   `gcd(n, q^2 - 1) = 1`, `x ↦ D_n(x, a)` is bijective on `F_q` (and `a = 0`, `gcd(n, q - 1) = 1`).
-/

namespace DicksonPoly

open Polynomial

/-- Dickson polynomial of the first kind evaluated at `(x, a)` over any `CommRing R`. -/
def dicksonEval {R : Type*} [CommRing R] (n : ℕ) (x a : R) : R :=
  match n with
  | 0 => 2
  | 1 => x
  | k + 2 => x * dicksonEval (k + 1) x a - a * dicksonEval k x a

@[simp] theorem dicksonEval_zero {R : Type*} [CommRing R] (x a : R) :
    dicksonEval 0 x a = 2 := rfl

@[simp] theorem dicksonEval_one {R : Type*} [CommRing R] (x a : R) :
    dicksonEval 1 x a = x := rfl

theorem dicksonEval_succ_succ {R : Type*} [CommRing R] (k : ℕ) (x a : R) :
    dicksonEval (k + 2) x a = x * dicksonEval (k + 1) x a - a * dicksonEval k x a := rfl

/-- Exact Waring functional equation `D_n(u + v, u * v) = u^n + v^n` over any `CommRing`. -/
theorem waring_identity {R : Type*} [CommRing R] (n : ℕ) (u v : R) :
    dicksonEval n (u + v) (u * v) = u ^ n + v ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [dicksonEval]; ring
    | 1 => simp [dicksonEval]
    | k + 2 =>
      rw [dicksonEval_succ_succ, ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- Parity symmetry `D_n(-x, a) = (-1)^n * D_n(x, a)`. -/
theorem dicksonEval_neg {R : Type*} [CommRing R] (n : ℕ) (x a : R) :
    dicksonEval n (-x) a = (-1 : R) ^ n * dicksonEval n x a := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [dicksonEval]
    | 1 => simp [dicksonEval]
    | k + 2 =>
      rw [dicksonEval_succ_succ, dicksonEval_succ_succ, ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- Degenerate `a = 0` specialization: `D_n(x, 0) = x^n` for `n ≥ 1`. -/
theorem dicksonEval_zero_param {R : Type*} [CommRing R] (n : ℕ) (hn : 1 ≤ n) (x : R) :
    dicksonEval n x 0 = x ^ n := by
  match n with
  | 0 => omega
  | 1 => simp [dicksonEval]
  | k + 2 =>
    rw [dicksonEval_succ_succ, zero_mul, sub_zero, dicksonEval_zero_param (k + 1) (by omega) x]
    ring

/-- Chebyshev polynomial of the first kind `T_n(x)` over any `CommRing`. -/
def chebyshevT {R : Type*} [CommRing R] (n : ℕ) (x : R) : R :=
  match n with
  | 0 => 1
  | 1 => x
  | k + 2 => 2 * x * chebyshevT (k + 1) x - chebyshevT k x

/-- Exact Chebyshev specialization `D_n(2 * x, 1) = 2 * T_n(x)`. -/
theorem dicksonEval_chebyshev {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    dicksonEval n (2 * x) 1 = 2 * chebyshevT n x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [dicksonEval, chebyshevT]
    | 1 => simp [dicksonEval, chebyshevT]
    | k + 2 =>
      rw [dicksonEval_succ_succ, chebyshevT, ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- Dickson polynomial as a formal polynomial `D_n(X, a) ∈ R[X]`. -/
noncomputable def dicksonPoly {R : Type*} [CommRing R] (n : ℕ) (a : R) : R[X] :=
  dicksonEval n X (C a)

/-- Evaluation of `dicksonPoly n a` at `x` equals `dicksonEval n x a`. -/
theorem eval_dicksonPoly {R : Type*} [CommRing R] (n : ℕ) (x a : R) :
    (dicksonPoly n a).eval x = dicksonEval n x a := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [dicksonPoly, dicksonEval]
    | 1 => simp [dicksonPoly, dicksonEval]
    | k + 2 =>
      dsimp [dicksonPoly, dicksonEval]
      rw [eval_sub, eval_mul, eval_X, eval_mul, eval_C]
      have h1 : eval x (dicksonEval (k + 1) X (C a)) = dicksonEval (k + 1) x a := ih (k + 1) (by omega)
      have h0 : eval x (dicksonEval k X (C a)) = dicksonEval k x a := ih k (by omega)
      rw [h1, h0]

/-- `dicksonPoly n a` is monic of exact degree `n` for every `n ≥ 1` over any nontrivial `CommRing`. -/
theorem dicksonPoly_monic_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (hn : 1 ≤ n) (a : R) :
    (dicksonPoly n a).Monic ∧ (dicksonPoly n a).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      simp [dicksonPoly, dicksonEval, monic_X, natDegree_X]
    | 2 =>
      have hform : dicksonPoly 2 a = X ^ 2 - C (2 * a) := by
        dsimp [dicksonPoly, dicksonEval]
        simp only [map_mul, map_ofNat]
        ring
      rw [hform]
      constructor
      · exact monic_X_pow_sub_C (2 * a) (by norm_num)
      · exact natDegree_X_pow_sub_C (2 * a)
    | k + 3 =>
      obtain ⟨hm1, hd1⟩ := ih (k + 2) (by omega) (by omega)
      obtain ⟨_, hd0⟩ := ih (k + 1) (by omega) (by omega)
      have hrec : dicksonPoly (k + 3) a = X * dicksonPoly (k + 2) a - C a * dicksonPoly (k + 1) a := rfl
      rw [hrec]
      have hdeg_left : (X * dicksonPoly (k + 2) a).natDegree = k + 3 := by
        refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
        · calc (X * dicksonPoly (k + 2) a).natDegree
              ≤ X.natDegree + (dicksonPoly (k + 2) a).natDegree := natDegree_mul_le
            _ = 1 + (k + 2) := by rw [natDegree_X, hd1]
            _ = k + 3 := by omega
        · rw [show k + 3 = (k + 2) + 1 by omega, coeff_X_mul]
          have hlc : (dicksonPoly (k + 2) a).coeff (k + 2) = 1 := by
            have := hm1.leadingCoeff
            rw [Polynomial.leadingCoeff, hd1] at this
            exact this
          rw [hlc]
          exact one_ne_zero
      have hdeg_right : (C a * dicksonPoly (k + 1) a).natDegree < (X * dicksonPoly (k + 2) a).natDegree := by
        rw [hdeg_left]
        calc (C a * dicksonPoly (k + 1) a).natDegree
            ≤ (C a).natDegree + (dicksonPoly (k + 1) a).natDegree := natDegree_mul_le
          _ = 0 + (k + 1) := by rw [natDegree_C, hd0]
          _ < k + 3 := by omega
      have hm_left : (X * dicksonPoly (k + 2) a).Monic := monic_X.mul hm1
      constructor
      · exact hm_left.sub_of_left (by
          rw [degree_eq_natDegree hm_left.ne_zero]
          exact lt_of_le_of_lt (degree_le_natDegree) (by
            exact_mod_cast hdeg_right))
      · rw [natDegree_sub_eq_left_of_natDegree_lt hdeg_right, hdeg_left]

/-- Exact composition semigroup identity `D_{m * n}(x, a) = D_m(D_n(x, a), a^n)` over any `CommRing`,
proved by factoring `T^2 - x T + a` in the quadratic quotient ring `R[T] / (T^2 - x T + a)`. -/
theorem dickson_comp_semigroup {R : Type*} [CommRing R] (m n : ℕ) (x a : R) :
    dicksonEval (m * n) x a = dicksonEval m (dicksonEval n x a) (a ^ n) := by
  -- Use the universal two-step linear recurrence on the 2x2 pair `(u, v)` with `u+v=x, u*v=a`
  -- Wait: even simpler! Direct strong induction on `m` using the product-to-sum identity:
  -- `D_{p+n}(x, a) + a^n * D_{p-n}(x, a) = D_p(x, a) * D_n(x, a)`!
  have hprod : ∀ p q : ℕ, q ≤ p →
      dicksonEval (p + q) x a + a ^ q * dicksonEval (p - q) x a =
      dicksonEval p x a * dicksonEval q x a := by
    intro p q
    induction q using Nat.strong_induction_on generalizing p with
    | ind q ih =>
      intro hqp
      match q with
      | 0 => simp [dicksonEval]; ring
      | 1 =>
        match p with
        | 0 => omega
        | k + 1 =>
          simp only [show k + 1 + 1 = k + 2 by omega, show k + 1 - 1 = k by omega, pow_one, dicksonEval_one]
          rw [dicksonEval_succ_succ]
          ring
      | r + 2 =>
        have h1 := ih (r + 1) (by omega) p (by omega)
        have h0 := ih r (by omega) p (by omega)
        have h2 := ih (r + 1) (by omega) (p + 1) (by omega)
        -- Multiply h1 by x, subtract a * h0, match recurrence on both sides!
        have hp_add : dicksonEval (p + (r + 2)) x a =
            x * dicksonEval (p + (r + 1)) x a - a * dicksonEval (p + r) x a := by
          have : p + (r + 2) = (p + r) + 2 := by omega
          rw [this, dicksonEval_succ_succ]
          simp [show p + r + 1 = p + (r + 1) by omega]
        have hp_sub : dicksonEval (p - r) x a =
            x * dicksonEval (p - (r + 1)) x a - a * dicksonEval (p - (r + 2)) x a := by
          have : p - r = (p - (r + 2)) + 2 := by omega
          rw [this, dicksonEval_succ_succ]
          have : p - (r + 2) + 1 = p - (r + 1) := by omega
          rw [this]
        rw [hp_add, dicksonEval_succ_succ]
        have hkey : a ^ (r + 1) * x * dicksonEval (p - (r + 1)) x a - a ^ (r + 1) * dicksonEval (p - r) x a =
            a ^ (r + 2) * dicksonEval (p - (r + 2)) x a := by
          linear_combination -a ^ (r + 1) * hp_sub
        linear_combination x * h1 - a * h0 - hkey
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [dicksonEval]
    | 1 => simp [dicksonEval]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hp := hprod ((k + 1) * n) n (by nlinarith)
      have hadd : (k + 1) * n + n = (k + 2) * n := by ring
      have hsub : (k + 1) * n - n = k * n := by
        rw [show (k + 1) * n = k * n + n by ring, Nat.add_sub_cancel]
      rw [hadd, hsub] at hp
      rw [dicksonEval_succ_succ, ← h1, ← h0]
      linear_combination hp

/-- Degenerate finite-field permutation sufficiency (`a = 0`): if `gcd(n, |F*|) = 1`
(i.e. `gcd(n, q - 1) = 1`), `x ↦ D_n(x, 0) = x^n` is bijective on any finite field `F`. -/
theorem dickson_perm_zero_param {F : Type*} [Field F] [Fintype F]
    (n : ℕ) (hn : 1 ≤ n) (hcop : Nat.Coprime n (Fintype.card F - 1)) :
    Function.Bijective (fun x : F => dicksonEval n x 0) := by
  have heq : (fun x : F => dicksonEval n x 0) = fun x : F => x ^ n := by
    funext x; exact dicksonEval_zero_param n hn x
  rw [heq]
  have hcard : 0 < Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F); omega
  have hcop' : IsCoprime (n : ℤ) ((Fintype.card F - 1 : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr hcop
  -- Find k : ℕ with n * k ≡ 1 (mod q - 1)
  have hmod : ∃ k : ℕ, 1 ≤ k ∧ (n * k) % (Fintype.card F - 1) = 1 % (Fintype.card F - 1) := by
    obtain ⟨s, t, hst⟩ := hcop'
    set m : ℕ := Fintype.card F - 1
    let k0 : ℤ := s % (m : ℤ)
    have hk0_nn : 0 ≤ k0 := Int.emod_nonneg s (by exact_mod_cast (Nat.ne_of_gt hcard))
    let k : ℕ := k0.toNat + m
    refine ⟨k, by omega, ?_⟩
    have hzk : ((n * k : ℕ) : ℤ) % (m : ℤ) = 1 % (m : ℤ) := by
      have : ((n * k : ℕ) : ℤ) = (n : ℤ) * (s % (m : ℤ)) + (n : ℤ) * (m : ℤ) := by
        simp only [k, k0]; push_cast; rw [Int.toNat_of_nonneg hk0_nn]; ring
      rw [this, Int.add_mul_emod_self_right, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have hs1 : (n : ℤ) * s = 1 - t * (m : ℤ) := by linarith
      rw [hs1, Int.sub_mul_emod_self_right]
    exact_mod_cast hzk
  obtain ⟨k, hk1, hnk⟩ := hmod
  have hinv : ∀ x : F, (x ^ n) ^ k = x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_pow (by omega), zero_pow (by omega)]
    · rw [← pow_mul]
      have hferm : x ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx
      have hdiv : n * k = (Fintype.card F - 1) * (n * k / (Fintype.card F - 1)) +
          1 % (Fintype.card F - 1) := by
        rw [← hnk]; exact (Nat.div_add_mod _ _).symm
      by_cases hm1 : Fintype.card F - 1 = 1
      · rw [hm1] at hferm
        rw [show n * k = 1 * (n * k) by ring, pow_mul, hferm, one_pow]
        have hF2 : Fintype.card F = 2 := by omega
        have : x ^ 1 = 1 := hferm
        simpa using this.symm
      · rw [hdiv, pow_add, pow_mul, hferm, one_pow, one_mul, Nat.mod_eq_of_lt (by omega), pow_one]
  exact Function.bijective_iff_has_inverse.mpr ⟨fun x => x ^ k, hinv, fun x => by
    have := hinv x; rw [← pow_mul, mul_comm, pow_mul] at this; exact this⟩

/-- Nöbauer's finite-field permutation theorem (`a ≠ 0`): if `gcd(n, q^2 - 1) = 1`
for a finite field `F` of cardinality `q`, then `x ↦ D_n(x, a)` is bijective on `F`
via an explicit polynomial inverse `x ↦ D_k(x, a^n)` where `n * k ≡ 1 (mod q^2 - 1)`. -/
theorem dickson_perm_nonzero_param {F : Type*} [Field F] [Fintype F]
    (n : ℕ) (a : F) (ha : a ≠ 0) (hcop : Nat.Coprime n (Fintype.card F ^ 2 - 1)) :
    Function.Bijective (fun x : F => dicksonEval n x a) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq4 : 4 ≤ q ^ 2 := by nlinarith
  have hM : 0 < q ^ 2 - 1 := by omega
  have hcop' : IsCoprime (n : ℤ) ((q ^ 2 - 1 : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr hcop
  obtain ⟨s, t, hst⟩ := hcop'
  let k0 : ℤ := s % ((q ^ 2 - 1 : ℕ) : ℤ)
  have hk0_nn : 0 ≤ k0 := Int.emod_nonneg s (by exact_mod_cast (Nat.ne_of_gt hM))
  let k : ℕ := k0.toNat + (q ^ 2 - 1)
  have hnk : (n * k) % (q ^ 2 - 1) = 1 := by
    have hzk : ((n * k : ℕ) : ℤ) % ((q ^ 2 - 1 : ℕ) : ℤ) = 1 % ((q ^ 2 - 1 : ℕ) : ℤ) := by
      have : ((n * k : ℕ) : ℤ) = (n : ℤ) * (s % ((q ^ 2 - 1 : ℕ) : ℤ)) +
          (n : ℤ) * ((q ^ 2 - 1 : ℕ) : ℤ) := by
        simp only [k, k0]; push_cast; rw [Int.toNat_of_nonneg hk0_nn]; ring
      rw [this, Int.add_mul_emod_self_right, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have hs1 : (n : ℤ) * s = 1 - t * ((q ^ 2 - 1 : ℕ) : ℤ) := by linarith
      rw [hs1, Int.sub_mul_emod_self_right]
    have hlt : 1 < q ^ 2 - 1 := by omega
    have h1 : (1 : ℕ) % (q ^ 2 - 1) = 1 := Nat.mod_eq_of_lt hlt
    have : (n * k) % (q ^ 2 - 1) = 1 % (q ^ 2 - 1) := by exact_mod_cast hzk
    rw [this, h1]
  -- General fixed-point lemma: D_{n*k}(x, c) = x for every x ∈ F and c ≠ 0!
  have hfixed_gen : ∀ (x c : F), c ≠ 0 → dicksonEval (n * k) x c = x := by
    intro x c hc
    have hdiv : n * k = (q ^ 2 - 1) * (n * k / (q ^ 2 - 1)) + 1 := by
      have hdm := Nat.div_add_mod (n * k) (q ^ 2 - 1)
      rw [hnk] at hdm
      exact hdm.symm
    let f : F[X] := X ^ 2 - C x * X + C c
    have hf_monic : f.Monic := by
      dsimp [f]
      have h1 : (X ^ 2 - C x * X : F[X]).Monic := by
        apply (monic_X_pow 2).sub_of_left
        have hlt : (C x * X).natDegree < (X ^ 2 : F[X]).natDegree := by
          rw [natDegree_X_pow]
          calc (C x * X).natDegree ≤ (C x).natDegree + X.natDegree := natDegree_mul_le
            _ = 0 + 1 := by rw [natDegree_C, natDegree_X]
            _ < 2 := by norm_num
        rw [degree_eq_natDegree (monic_X_pow 2).ne_zero]
        exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hlt)
      apply h1.add_of_left
      have hdeg1 : (X ^ 2 - C x * X : F[X]).natDegree = 2 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow 2
        · rw [natDegree_X_pow]
          calc (C x * X).natDegree ≤ (C x).natDegree + X.natDegree := natDegree_mul_le
            _ = 0 + 1 := by rw [natDegree_C, natDegree_X]
            _ < 2 := by norm_num
      rw [degree_eq_natDegree h1.ne_zero, hdeg1]
      exact lt_of_le_of_lt degree_C_le (by norm_num)
    have hf_deg : f.natDegree = 2 := by
      have hdeg1 : (X ^ 2 - C x * X : F[X]).natDegree = 2 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow 2
        · rw [natDegree_X_pow]
          calc (C x * X).natDegree ≤ (C x).natDegree + X.natDegree := natDegree_mul_le
            _ = 0 + 1 := by rw [natDegree_C, natDegree_X]
            _ < 2 := by norm_num
      dsimp [f]
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact hdeg1
      · rw [hdeg1, natDegree_C]; norm_num
    by_cases hroot : ∃ u : F, f.eval u = 0
    · obtain ⟨u, hu⟩ := hroot
      have huv_eq : u ^ 2 - x * u + c = 0 := by simpa [f] using hu
      let v : F := x - u
      have hsum : u + v = x := by dsimp [v]; ring
      have hprod : u * v = c := by dsimp [v]; linear_combination -huv_eq
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; exact hc hprod.symm
      have hv_ne : v ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; exact hc hprod.symm
      have hpow_id : ∀ z : F, z ≠ 0 → z ^ (n * k) = z := by
        intro z hz
        have hq1 : z ^ (q - 1) = 1 := FiniteField.pow_card_sub_one_eq_one z hz
        have hq2_1 : z ^ (q ^ 2 - 1) = 1 := by
          have : q ^ 2 - 1 = (q - 1) * (q + 1) := by
            zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
          rw [this, pow_mul, hq1, one_pow]
        rw [hdiv, pow_add, pow_mul, hq2_1, one_pow, one_mul, pow_one]
      rw [← hsum, ← hprod, waring_identity, hpow_id u hu_ne, hpow_id v hv_ne]
    · push Not at hroot
      have hirr : Irreducible f := by
        have hlin_root : ∀ g : F[X], g.natDegree = 1 → ∃ r : F, g.eval r = 0 := by
          intro g hg
          set c1 : F := g.coeff 1
          set c0 : F := g.coeff 0
          have hg_eq : g = C c1 * X + C c0 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hg)
          have h1ne : c1 ≠ 0 := by
            change g.coeff 1 ≠ 0
            rw [← hg]; exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, natDegree_zero] at hg; omega)
          refine ⟨-c0 * c1⁻¹, ?_⟩
          rw [hg_eq, eval_add, eval_mul, eval_C, eval_X, eval_C]
          field_simp [h1ne]
          ring
        refine ⟨?_, ?_⟩
        · intro hu
          have := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        · intro g h hgh
          have hgn : g ≠ 0 := by intro h0; rw [h0, zero_mul] at hgh; exact hf_monic.ne_zero hgh
          have hhn : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hgh; exact hf_monic.ne_zero hgh
          have hdeg_sum : g.natDegree + h.natDegree = 2 := by
            rw [← natDegree_mul hgn hhn, ← hgh, hf_deg]
          by_cases hg0 : g.natDegree = 0
          · left
            rw [Polynomial.eq_C_of_natDegree_eq_zero hg0]
            have hc0 : g.coeff 0 ≠ 0 := by
              intro hz; apply hgn; rw [Polynomial.eq_C_of_natDegree_eq_zero hg0, hz, map_zero]
            exact (isUnit_iff_ne_zero.mpr hc0).map C
          · by_cases hh0 : h.natDegree = 0
            · right
              rw [Polynomial.eq_C_of_natDegree_eq_zero hh0]
              have hc0 : h.coeff 0 ≠ 0 := by
                intro hz; apply hhn; rw [Polynomial.eq_C_of_natDegree_eq_zero hh0, hz, map_zero]
              exact (isUnit_iff_ne_zero.mpr hc0).map C
            · exfalso
              obtain ⟨r, hr⟩ := hlin_root g (by omega)
              apply hroot r
              rw [hgh, eval_mul, hr, zero_mul]
      have : Fact (Irreducible f) := ⟨hirr⟩
      let pb := AdjoinRoot.powerBasis hf_monic.ne_zero
      letI : Fintype (AdjoinRoot f) := Fintype.ofEquiv (Fin pb.dim → F) pb.basis.equivFun.symm.toEquiv
      have hcardK : Fintype.card (AdjoinRoot f) = q ^ 2 := by
        have hdim : pb.dim = 2 := by
          change f.natDegree = 2
          exact hf_deg
        calc Fintype.card (AdjoinRoot f)
            = Fintype.card (Fin pb.dim → F) := Fintype.card_congr pb.basis.equivFun.toEquiv
          _ = q ^ pb.dim := by simp [q]
          _ = q ^ 2 := by rw [hdim]
      let u : AdjoinRoot f := AdjoinRoot.root f
      let v : AdjoinRoot f := AdjoinRoot.of f x - u
      have huv_eq : u ^ 2 - AdjoinRoot.of f x * u + AdjoinRoot.of f c = 0 := by
        have := AdjoinRoot.eval₂_root f
        simpa [f, u] using this
      have hsum : u + v = AdjoinRoot.of f x := by dsimp [v]; ring
      have hprod : u * v = AdjoinRoot.of f c := by dsimp [v]; linear_combination -huv_eq
      have hcK : AdjoinRoot.of f c ≠ 0 := by
        intro h0
        exact hc ((AdjoinRoot.of f).injective (by simpa using h0))
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; exact hcK hprod.symm
      have hv_ne : v ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; exact hcK hprod.symm
      have hpowK : ∀ z : AdjoinRoot f, z ≠ 0 → z ^ (n * k) = z := by
        intro z hz
        have hz1 : z ^ (q ^ 2 - 1) = 1 := by
          rw [← hcardK]; exact FiniteField.pow_card_sub_one_eq_one z hz
        rw [hdiv, pow_add, pow_mul, hz1, one_pow, one_mul, pow_one]
      have hhom : ∀ (t : ℕ) (y b : F),
          AdjoinRoot.of f (dicksonEval t y b) = dicksonEval t (AdjoinRoot.of f y) (AdjoinRoot.of f b) := by
        intro t y b
        induction t using Nat.strong_induction_on with
        | ind t iht =>
          match t with
          | 0 => simp [dicksonEval, map_ofNat]
          | 1 => simp [dicksonEval]
          | r + 2 =>
            rw [dicksonEval_succ_succ, dicksonEval_succ_succ, map_sub, map_mul, map_mul,
                iht (r + 1) (by omega), iht r (by omega)]
      apply (AdjoinRoot.of f).injective
      rw [hhom, ← hsum, ← hprod, waring_identity, hpowK u hu_ne, hpowK v hv_ne]
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => dicksonEval k y (a ^ n), ?_, ?_⟩
  · intro x
    dsimp only
    rw [← dickson_comp_semigroup k n x a, mul_comm k n, hfixed_gen x a ha]
  · intro y
    dsimp only
    have hank : (a ^ n) ^ k = a := by
      rw [← pow_mul]
      have hdiv : n * k = (q ^ 2 - 1) * (n * k / (q ^ 2 - 1)) + 1 := by
        have hdm := Nat.div_add_mod (n * k) (q ^ 2 - 1)
        rw [hnk] at hdm
        exact hdm.symm
      have hq1 : a ^ (q - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
      have hq2_1 : a ^ (q ^ 2 - 1) = 1 := by
        have : q ^ 2 - 1 = (q - 1) * (q + 1) := by
          zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
        rw [this, pow_mul, hq1, one_pow]
      rw [hdiv, pow_add, pow_mul, hq2_1, one_pow, one_mul, pow_one]
    have hswap : dicksonEval n (dicksonEval k y (a ^ n)) a =
        dicksonEval n (dicksonEval k y (a ^ n)) ((a ^ n) ^ k) := by rw [hank]
    rw [hswap, ← dickson_comp_semigroup n k y (a ^ n)]
    exact hfixed_gen y (a ^ n) (pow_ne_zero n ha)

end DicksonPoly
