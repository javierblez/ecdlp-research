import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pohlig-Hellman Solver Invariants (`T-7889` / `R989`)

Machine-checks the four structural invariants underlying `verify_t7889.py`:
1. `order_cert_of_prime_divisors`: exact generator order certification — if
   `n • P = 0` (`n > 0`) and `(n / ℓ) • P ≠ 0` for every prime `ℓ ∣ n`, then
   `addOrderOf P = n`.
2. `bsgs_collision_sound` & `bsgs_digit_exists`: BSGS soundness and completeness
   for each order-`ℓ` prime-factor sub-DLP.
3. `ladic_eval_lt_pow`: any list of `e` digits `< ℓ` evaluates to an integer
   strictly less than `ℓ^e`.
4. `list_crt_unique`: arbitrary-length pairwise-coprime CRT uniqueness
   `(ms.prod : ℤ) ∣ (x - y)` from per-modulus divisibility.
-/

namespace ECDLP.R989.Solver

section OrderCertification

/-- Exact generator-order certification in any `AddCommGroup G`:
if `n > 0`, `n • P = 0`, and `(n / ℓ) • P ≠ 0` for every prime divisor `ℓ ∣ n`,
then `addOrderOf P = n`. -/
theorem order_cert_of_prime_divisors {G : Type*} [AddCommGroup G]
    (P : G) (n : ℕ) (hn : 0 < n)
    (hzero : n • P = 0)
    (hmax : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → (n / ℓ) • P ≠ 0) :
    addOrderOf P = n := by
  have hdvd : addOrderOf P ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hzero
  have hord_pos : 0 < addOrderOf P := Nat.pos_of_dvd_of_pos hdvd hn
  rcases hdvd with ⟨q, hq⟩
  by_cases hq1 : q = 1
  · subst hq1
    omega
  · have hq_ge2 : 2 ≤ q := by
      have hq_pos : 0 < q := by
        by_contra h
        have hq0 : q = 0 := by omega
        subst hq0
        simp at hq
        omega
      omega
    obtain ⟨ℓ, hℓ_prime, hℓ_dvd_q⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
    have hℓ_dvd_n : ℓ ∣ n := by
      rw [hq]
      exact dvd_mul_of_dvd_right hℓ_dvd_q _
    rcases hℓ_dvd_q with ⟨m, hm⟩
    have hdiv : n / ℓ = addOrderOf P * m := by
      have hmul : n = (addOrderOf P * m) * ℓ := by
        rw [hq, hm]
        ring
      rw [hmul, Nat.mul_div_cancel _ hℓ_prime.pos]
    have hzero_div : (n / ℓ) • P = 0 := by
      rw [hdiv, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    exact absurd hzero_div (hmax ℓ hℓ_prime hℓ_dvd_n)

end OrderCertification

section BSGSAndLAdic

/-- BSGS soundness in any `AddCommGroup G`: if baby step `j • P` collides with
giant step `Q - (i * m) • P`, then `(i * m + j) • P = Q`. -/
theorem bsgs_collision_sound {G : Type*} [AddCommGroup G]
    (P Q : G) (m i j : ℕ)
    (hcoll : j • P = Q - (i * m) • P) :
    (i * m + j) • P = Q := by
  rw [add_nsmul, hcoll, add_sub_cancel]

/-- BSGS completeness: for `m > 0` and any `d < m * g`, `d = (d / m) * m + d % m`
with `d / m < g` and `d % m < m`. -/
theorem bsgs_digit_exists (m g d : ℕ) (hm : 0 < m) (hd : d < m * g) :
    d = (d / m) * m + d % m ∧ d / m < g ∧ d % m < m := by
  refine ⟨?_, ?_, Nat.mod_lt d hm⟩
  · have h := Nat.div_add_mod d m
    linarith
  · exact (Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm]; exact hd)

/-- Evaluate a little-endian list of `ℓ`-adic digits `[d₀, d₁, ..., d_{e-1}]`. -/
def evalLAdic (ℓ : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + ℓ * evalLAdic ℓ ds

/-- Every list of `e` digits strictly less than `ℓ` evaluates to an integer `< ℓ^e`. -/
theorem ladic_eval_lt_pow (ℓ : ℕ) :
    ∀ (ds : List ℕ), (∀ d ∈ ds, d < ℓ) → evalLAdic ℓ ds < ℓ ^ ds.length
  | [], _ => by simp [evalLAdic]
  | d :: ds, hds => by
    simp only [evalLAdic, List.length_cons, pow_succ']
    have hd : d < ℓ := hds d (List.mem_cons_self ..)
    have hrest : evalLAdic ℓ ds < ℓ ^ ds.length :=
      ladic_eval_lt_pow ℓ ds (fun x hx => hds x (List.mem_cons_of_mem _ hx))
    have hstep : evalLAdic ℓ ds + 1 ≤ ℓ ^ ds.length := hrest
    nlinarith

end BSGSAndLAdic

section ListCRT

/-- Helper: if `Nat.Coprime m n`, `(m : ℤ) ∣ z`, and `(n : ℤ) ∣ z`, then `((m * n : ℕ) : ℤ) ∣ z`. -/
theorem coprime_mul_dvd_int (m n : ℕ) (hcop : Nat.Coprime m n) (z : ℤ)
    (hm : (m : ℤ) ∣ z) (hn : (n : ℤ) ∣ z) :
    ((m * n : ℕ) : ℤ) ∣ z := by
  have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
    have hg := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one] at hg
    simpa [Nat.cast_one] using hg.symm
  rcases hm with ⟨qm, hqm⟩
  rcases hn with ⟨qn, hqn⟩
  refine ⟨qn * Nat.gcdA m n + qm * Nat.gcdB m n, ?_⟩
  push_cast
  linear_combination -z * hbez + (n : ℤ) * Nat.gcdB m n * hqm + (m : ℤ) * Nat.gcdA m n * hqn

/-- Helper: if `m` is coprime to every element of `ms`, then `m` is coprime to `ms.prod`. -/
private theorem coprime_list_prod (m : ℕ) :
    ∀ (ms : List ℕ), (∀ a ∈ ms, Nat.Coprime m a) → Nat.Coprime m ms.prod
  | [], _ => by simp
  | a :: as, h => by
    rw [List.prod_cons]
    exact Nat.Coprime.mul_right (h a (List.mem_cons_self ..))
      (coprime_list_prod m as (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Arbitrary-list pairwise-coprime CRT uniqueness: if `ms : List ℕ` is pairwise coprime
and every `m ∈ ms` divides `x - y` in `ℤ`, then `(ms.prod : ℤ) ∣ (x - y)`. -/
theorem list_crt_unique :
    ∀ (ms : List ℕ) (x y : ℤ),
      ms.Pairwise Nat.Coprime →
      (∀ m ∈ ms, (m : ℤ) ∣ (x - y)) →
      ((ms.prod : ℕ) : ℤ) ∣ (x - y)
  | [], x, y, _, _ => by simp
  | m :: ms, x, y, hpw, hdvd => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hcop_head, hpw_tail⟩
    have hm : (m : ℤ) ∣ (x - y) := hdvd m (List.mem_cons_self ..)
    have htail : ((ms.prod : ℕ) : ℤ) ∣ (x - y) :=
      list_crt_unique ms x y hpw_tail (fun a ha => hdvd a (List.mem_cons_of_mem _ ha))
    have hcop_prod : Nat.Coprime m ms.prod := coprime_list_prod m ms hcop_head
    simpa [List.prod_cons] using coprime_mul_dvd_int m ms.prod hcop_prod (x - y) hm htail

end ListCRT

end ECDLP.R989.Solver
