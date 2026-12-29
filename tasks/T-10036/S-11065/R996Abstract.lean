import Mathlib

namespace ECDLP.R996.Abstract

open Polynomial Matrix

/-- A finite additive group of prime order `r` is isomorphic to `ZMod r` as an
additive group. -/
theorem addEquiv_zmod_of_card_prime
    {G : Type*} [AddCommGroup G] [Fintype G]
    (r : ℕ) [Fact r.Prime] (hcyc : IsAddCyclic G) (hcard : Fintype.card G = r) :
    Nonempty (ZMod r ≃+ G) := by
  classical
  have hnat : Nat.card G = r := by
    rw [Nat.card_eq_fintype_card, hcard]
  have h := zmodAddCyclicAddEquiv (G := G) hcyc
  rw [hnat] at h
  exact ⟨h⟩

/-- Any additive automorphism of `ZMod r` is multiplication by the scalar
`g 1`. -/
theorem addEquiv_zmod_eq_mul_apply
    (r : ℕ) [Fact r.Prime] (g : ZMod r ≃+ ZMod r) (x : ZMod r) :
    g x = g 1 * x := by
  have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  have hx : x = (x.val : ℕ) • (1 : ZMod r) := by
    rw [← ZMod.natCast_zmod_val x]
    simp [nsmul_eq_mul]
  calc
    g x = g ((x.val : ℕ) • (1 : ZMod r)) := congrArg g hx
    _ = (x.val : ℕ) • g 1 := map_nsmul g x.val 1
    _ = ((x.val : ℕ) : ZMod r) * g 1 := by rw [nsmul_eq_mul]
    _ = x * g 1 := by rw [ZMod.natCast_zmod_val]
    _ = g 1 * x := mul_comm _ _

/-- A cyclic additive group of prime order `r > 3` admitting an automorphism
of order 3 (i.e. `f^3 = id` and `f ≠ id`) has `r ≡ 1 (mod 6)`.  Moreover,
after identifying the group with `ZMod r`, the automorphism is multiplication
by a scalar `m` satisfying `m ^ 2 + m + 1 = 0` and `m ≠ 1`. -/
theorem cyclic_prime_order_three_automorphism
    {G : Type*} [AddCommGroup G] [Fintype G]
    (r : ℕ) [Fact r.Prime] (hr : 3 < r)
    (hcyc : IsAddCyclic G) (hcard : Fintype.card G = r)
    (f : G ≃+ G)
    (hf3 : ∀ x : G, f (f (f x)) = x)
    (hf_ne : f ≠ AddEquiv.refl G) :
    r % 6 = 1 ∧
      ∃ (e : ZMod r ≃+ G) (m : ZMod r),
        m ≠ 1 ∧ m ^ 2 + m + 1 = 0 ∧
          (∀ k : ZMod r, f (e k) = e (m * k)) := by
  classical
  have hrprime : r.Prime := Fact.out
  have hzero : NeZero r := ⟨hrprime.ne_zero⟩
  obtain ⟨e⟩ := addEquiv_zmod_of_card_prime r hcyc hcard
  let g : ZMod r ≃+ ZMod r := (e.trans f).trans e.symm
  have hge : ∀ k : ZMod r, f (e k) = e (g k) := by
    intro k
    simp [g]
  have hg3 : ∀ k : ZMod r, g (g (g k)) = k := by
    intro k
    have h := hf3 (e k)
    calc
      g (g (g k)) = e.symm (f (e (e.symm (f (e (e.symm (f (e k)))))))) := by
        simp [g]
      _ = e.symm (f (f (f (e k)))) := by simp
      _ = e.symm (e k) := by rw [h]
      _ = k := by simp
  let m : ZMod r := g 1
  have hmul : ∀ k : ZMod r, g k = m * k := by
    intro k
    rw [addEquiv_zmod_eq_mul_apply r g k]
  have hm3 : m ^ 3 = 1 := by
    have h := hg3 1
    rw [hmul, hmul, hmul] at h
    simpa [pow_three, mul_assoc, mul_comm, mul_left_comm] using h
  have hm_ne1 : m ≠ 1 := by
    intro hm
    apply hf_ne
    ext x
    have hx : x = e (e.symm x) := by simp
    calc
      f x = f (e (e.symm x)) := congrArg f hx
      _ = e (g (e.symm x)) := hge (e.symm x)
      _ = e (m * e.symm x) := by rw [hmul]
      _ = e (1 * e.symm x) := by rw [hm]
      _ = e (e.symm x) := by simp
      _ = x := by simp
  have hpoly : m ^ 2 + m + 1 = 0 := by
    have hfac : (m - 1) * (m ^ 2 + m + 1) = 0 := by
      have : (m - 1) * (m ^ 2 + m + 1) = m ^ 3 - 1 := by ring
      rw [this, hm3, sub_self]
    have hsub : m - 1 ≠ 0 := sub_ne_zero.mpr hm_ne1
    exact (mul_eq_zero.mp hfac).resolve_left hsub
  have hm_ne0 : m ≠ 0 := by
    intro h0
    rw [h0] at hpoly
    simp at hpoly
  have h3dvd : 3 ∣ r - 1 := by
    let u : (ZMod r)ˣ := Units.mk0 m hm_ne0
    have hu3 : u ^ 3 = 1 := by
      apply Units.ext
      simp [u, hm3]
    have hu1 : u ≠ 1 := by
      intro hu
      apply hm_ne1
      have := congrArg Units.val hu
      simpa [u] using this
    have hord : orderOf u = 3 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime hu3 hu1
    have hdvd : orderOf u ∣ Fintype.card (ZMod r)ˣ := orderOf_dvd_card
    rw [hord, ZMod.card_units r] at hdvd
    exact hdvd
  have h2dvd : 2 ∣ r - 1 := by
    have hodd : Odd r := hrprime.odd_of_ne_two (by omega)
    rcases hodd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have h6dvd : 6 ∣ r - 1 := by
    have hcop : Nat.Coprime 2 3 := by decide
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2dvd h3dvd
    simpa using h
  have hmod : r % 6 = 1 := by
    rcases h6dvd with ⟨k, hk⟩
    omega
  refine ⟨hmod, e, m, hm_ne1, hpoly, ?_⟩
  intro k
  rw [hge k, hmul k, mul_comm]

/-- For a prime `r > 3`, the polynomial `X^2 + X + 1` over `ZMod r` is not a
square (equivalently, it has no repeated-root factorization `(X - c)^2`). -/
theorem poly_X_sq_add_X_add_one_not_square
    (r : ℕ) [Fact r.Prime] (hr : 3 < r)
    (q : Polynomial (ZMod r)) :
    q ^ 2 ≠ Polynomial.X ^ 2 + Polynomial.X + 1 := by
  classical
  have hrprime : r.Prime := Fact.out
  have h3ne : (3 : ZMod r) ≠ 0 := by
    intro h
    have hdvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h
    have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h
    have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  intro hsq
  -- The right-hand side has degree 2, so `q` has degree 1.
  have hdegR : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod r)).natDegree = 2 := by
    have hlin : (Polynomial.X + 1 : Polynomial (ZMod r)).natDegree = 1 := by
      simp
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · rw [hlin, Polynomial.natDegree_X_pow]
      norm_num
  have hq2deg : (q ^ 2).natDegree = 2 := by
    rw [hsq, hdegR]
  have hqdeg : q.natDegree = 1 := by
    have hpow : (q ^ 2).natDegree = 2 * q.natDegree :=
      Polynomial.natDegree_pow q 2
    rw [hq2deg] at hpow
    omega
  let a : ZMod r := q.coeff 1
  let b : ZMod r := q.coeff 0
  have hq : q = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    have hle : q.natDegree ≤ 1 := by omega
    simpa [a, b] using Polynomial.eq_X_add_C_of_natDegree_le_one hle
  -- Evaluate the polynomial identity at `0`, `1`, and `-1`.
  have heval : ∀ t : ZMod r, (a * t + b) ^ 2 = t ^ 2 + t + 1 := by
    intro t
    have h := congrArg (Polynomial.eval t) hsq
    simp [hq] at h
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using h
  have h0 : b ^ 2 = 1 := by
    have := heval 0
    simpa using this
  have h1 : (a + b) ^ 2 = 3 := by
    have h := heval 1
    rw [show (1 : ZMod r) ^ 2 + 1 + 1 = 3 by norm_num] at h
    simpa using h
  have hm1 : (-a + b) ^ 2 = 1 := by
    have := heval (-1)
    simpa using this
  -- Algebraically derive `3 = 0`, a contradiction.
  have e1 : a ^ 2 + 2 * a * b = 2 := by
    have := h1
    rw [show (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 by ring, h0] at this
    linear_combination this
  have e2 : a ^ 2 = 2 * a * b := by
    have := hm1
    rw [show (-a + b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 by ring, h0] at this
    linear_combination this
  have e3 : (2 : ZMod r) * a ^ 2 = 2 := by
    linear_combination e1 + e2
  have e4 : a ^ 2 = 1 := by
    have h' : (2 : ZMod r) * a ^ 2 = (2 : ZMod r) * 1 := by simpa using e3
    exact mul_left_cancel₀ h2ne h'
  have e5 : 2 * a * b = 1 := by
    rw [← e2, e4]
  have e6 : (2 * a * b) ^ 2 = 1 := by
    rw [e5]
    norm_num
  have e7 : (4 : ZMod r) * a ^ 2 * b ^ 2 = 1 := by
    calc
      (4 : ZMod r) * a ^ 2 * b ^ 2 = (2 * a * b) ^ 2 := by ring
      _ = 1 := e6
  rw [e4, h0] at e7
  have hfour : (4 : ZMod r) = 1 := by simpa using e7
  have h3 : (3 : ZMod r) = 0 := by
    linear_combination hfour
  exact h3ne h3

/-- Any `2 × 2` matrix over `F_r`, `r > 3`, with characteristic polynomial
`X^2 + X + 1` is not a scalar matrix. -/
theorem matrix_not_scalar_of_charpoly
    (r : ℕ) [Fact r.Prime] (hr : 3 < r)
    (A : Matrix (Fin 2) (Fin 2) (ZMod r))
    (hA : A.charpoly = Polynomial.X ^ 2 + Polynomial.X + 1) :
    ∀ c : ZMod r, A ≠ Matrix.scalar (Fin 2) c := by
  intro c hAc
  have hcp : (Matrix.scalar (Fin 2) c).charpoly =
      (Polynomial.X - Polynomial.C c) ^ 2 := by
    rw [Matrix.scalar_apply, Matrix.charpoly_diagonal]
    simp [pow_two]
  have hpoly : (Polynomial.X - Polynomial.C c) ^ 2 =
      Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [← hcp, ← hAc, hA]
  exact poly_X_sq_add_X_add_one_not_square r hr
    (Polynomial.X - Polynomial.C c) hpoly

/-- Matrix non-scalarity in the equivalent `c • 1` formulation. -/
theorem matrix_not_smul_one_of_charpoly
    (r : ℕ) [Fact r.Prime] (hr : 3 < r)
    (A : Matrix (Fin 2) (Fin 2) (ZMod r))
    (hA : A.charpoly = Polynomial.X ^ 2 + Polynomial.X + 1) :
    ∀ c : ZMod r, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
  intro c h
  apply matrix_not_scalar_of_charpoly r hr A hA c
  rw [h]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

end ECDLP.R996.Abstract
