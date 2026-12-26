import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# T-9494 (`ECDLP.PohligHellman`): Pohlig–Hellman Subgroup Projection & CRT Uniqueness

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.PohligHellman`:
1. `ph_proj`: for any `[AddCommGroup G]`, `P : G` with `(r1 * r2) • P = 0`, and `n ≡ n1 [MOD r1]`,
   `r2 • (n • P) = n1 • (r2 • P)`.
2. `ph_crt_unique`: for all `r1 r2 n m : ℕ` with `Nat.Coprime r1 r2`,
   `n ≡ m [MOD r1] → n ≡ m [MOD r2] → n ≡ m [MOD r1 * r2]`.
3. `ph_reconstruct`: for any `[AddCommGroup G]`, `P : G` with `(r1 * r2) • P = 0`,
   `Nat.Coprime r1 r2`, `n ≡ m [MOD r1]`, and `n ≡ m [MOD r2]`, `n • P = m • P`.
4. Companion Pohlig–Hellman completeness & prime-power theorems:
   - `ph_proj_symm`: symmetric projection onto the `r2`-order subgroup `r1 • P`.
   - `ph_proj_order_zero` & `ph_proj_addOrderOf`: exact order `addOrderOf (r2 • P) = r1` when
     `addOrderOf P = r1 * r2`.
   - `ph_crt_exists_unique`: constructive existence and uniqueness of the canonical CRT lift
     in `[0, r1 * r2)` via `Nat.chineseRemainder`.
   - `ph_exact_dlog_recovery`: end-to-end exact recovery `m = n` from subgroup discrete logs
     `r2 • Q = n1 • (r2 • P)` and `r1 • Q = n2 • (r1 • P)`.
   - `ph_prime_power_digit_step`: prime-power `q ^ e` digit-extraction projection isolating the
     `k`-th base-`q` digit `d` in the order-`q` subgroup `⟨q ^ (e - 1) • P⟩`.
-/

namespace ECDLP.PohligHellman

/-! ## Section 1: Core Pohlig–Hellman Theorems (`ph_proj`, `ph_crt_unique`, `ph_reconstruct`) -/

/-- Helper: in any `AddCommGroup G`, if `r • x = 0` and `a ≡ b [MOD r]`, then `a • x = b • x`. -/
theorem nsmul_eq_of_modEq {G : Type*} [AddCommGroup G] {x : G} {r a b : ℕ}
    (hr : r • x = 0) (hmod : a ≡ b [MOD r]) :
    a • x = b • x := by
  have hred : ∀ k : ℕ, k • x = (k % r) • x := by
    intro k
    have hdiv : r * (k / r) + k % r = k := Nat.div_add_mod k r
    calc
      k • x = (r * (k / r) + k % r) • x := by rw [hdiv]
      _ = (k / r) • (r • x) + (k % r) • x := by rw [add_nsmul, mul_comm r (k / r), mul_nsmul']
      _ = (k % r) • x := by rw [hr, smul_zero, zero_add]
  rw [hred a, hred b, hmod]

/-- **Pohlig–Hellman Subgroup Projection (`ph_proj`)**:
for any `AddCommGroup G`, `P : G` with `(r1 * r2) • P = 0`, and `n, n1 : ℕ` with
`n ≡ n1 [MOD r1]`, projecting `n • P` by cofactor `r2` yields `r2 • (n • P) = n1 • (r2 • P)`. -/
theorem ph_proj {G : Type*} [AddCommGroup G] (P : G) {r1 r2 n n1 : ℕ}
    (hord : (r1 * r2) • P = 0) (hmod : n ≡ n1 [MOD r1]) :
    r2 • (n • P) = n1 • (r2 • P) := by
  have hr1 : r1 • (r2 • P) = 0 := by
    rw [← mul_nsmul', hord]
  calc
    r2 • (n • P) = n • (r2 • P) := by rw [← mul_nsmul', mul_comm r2 n, mul_nsmul']
    _ = n1 • (r2 • P) := nsmul_eq_of_modEq hr1 hmod

/-- **Pohlig–Hellman CRT Uniqueness (`ph_crt_unique`)**:
for coprime moduli `Nat.Coprime r1 r2`, congruence modulo `r1` and modulo `r2` implies
congruence modulo `r1 * r2`. -/
theorem ph_crt_unique {r1 r2 n m : ℕ}
    (hcop : Nat.Coprime r1 r2)
    (h1 : n ≡ m [MOD r1])
    (h2 : n ≡ m [MOD r2]) :
    n ≡ m [MOD r1 * r2] :=
  (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩

/-- **Pohlig–Hellman Reconstruction (`ph_reconstruct`)**:
for any `AddCommGroup G`, `P : G` with `(r1 * r2) • P = 0`, `Nat.Coprime r1 r2`,
`n ≡ m [MOD r1]`, and `n ≡ m [MOD r2]`, we have `n • P = m • P`. -/
theorem ph_reconstruct {G : Type*} [AddCommGroup G] (P : G) {r1 r2 n m : ℕ}
    (hord : (r1 * r2) • P = 0)
    (hcop : Nat.Coprime r1 r2)
    (h1 : n ≡ m [MOD r1])
    (h2 : n ≡ m [MOD r2]) :
    n • P = m • P :=
  nsmul_eq_of_modEq hord (ph_crt_unique hcop h1 h2)

/-! ## Section 2: Symmetric Projection, Exact Projected Order & Full CRT Recovery -/

/-- Symmetric Pohlig–Hellman projection onto the `r2`-order subgroup `⟨r1 • P⟩`. -/
theorem ph_proj_symm {G : Type*} [AddCommGroup G] (P : G) {r1 r2 n n2 : ℕ}
    (hord : (r1 * r2) • P = 0) (hmod : n ≡ n2 [MOD r2]) :
    r1 • (n • P) = n2 • (r1 • P) := by
  have hord' : (r2 * r1) • P = 0 := by rwa [mul_comm]
  exact ph_proj P hord' hmod

/-- Projected generator `r2 • P` is annihilated by `r1`. -/
theorem ph_proj_order_zero {G : Type*} [AddCommGroup G] (P : G) {r1 r2 : ℕ}
    (hord : (r1 * r2) • P = 0) :
    r1 • (r2 • P) = 0 := by
  rw [← mul_nsmul', hord]

/-- Exact additive order of the projected generator: if `addOrderOf P = r1 * r2` and `0 < r2`,
then `addOrderOf (r2 • P) = r1`. -/
theorem ph_proj_addOrderOf {G : Type*} [AddCommGroup G] (P : G) {r1 r2 : ℕ}
    (hord : addOrderOf P = r1 * r2) (hr2 : 0 < r2) :
    addOrderOf (r2 • P) = r1 := by
  rw [addOrderOf_nsmul' P (Nat.ne_of_gt hr2), hord, Nat.gcd_eq_right (dvd_mul_left r2 r1),
      Nat.mul_div_cancel _ hr2]

/-- Constructive CRT existence and uniqueness on `[0, r1 * r2)` via `Nat.chineseRemainder`. -/
theorem ph_crt_exists_unique {r1 r2 : ℕ} (hcop : Nat.Coprime r1 r2)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (n1 n2 : ℕ) :
    ∃! m : ℕ, m < r1 * r2 ∧ m ≡ n1 [MOD r1] ∧ m ≡ n2 [MOD r2] := by
  let cr := Nat.chineseRemainder hcop n1 n2
  have hpos : 0 < r1 * r2 := Nat.mul_pos hr1 hr2
  refine ⟨cr.val % (r1 * r2), ⟨Nat.mod_lt _ hpos, ?_, ?_⟩, ?_⟩
  · have hmod1 : cr.val % (r1 * r2) ≡ cr.val [MOD r1] :=
      (Nat.mod_modEq cr.val (r1 * r2)).of_dvd (dvd_mul_right r1 r2)
    exact hmod1.trans cr.property.1
  · have hmod2 : cr.val % (r1 * r2) ≡ cr.val [MOD r2] :=
      (Nat.mod_modEq cr.val (r1 * r2)).of_dvd (dvd_mul_left r2 r1)
    exact hmod2.trans cr.property.2
  · intro y ⟨hylt, hy1, hy2⟩
    have hm1 : cr.val % (r1 * r2) ≡ n1 [MOD r1] :=
      ((Nat.mod_modEq cr.val (r1 * r2)).of_dvd (dvd_mul_right r1 r2)).trans cr.property.1
    have hm2 : cr.val % (r1 * r2) ≡ n2 [MOD r2] :=
      ((Nat.mod_modEq cr.val (r1 * r2)).of_dvd (dvd_mul_left r2 r1)).trans cr.property.2
    have h1 : y ≡ cr.val % (r1 * r2) [MOD r1] := hy1.trans hm1.symm
    have h2 : y ≡ cr.val % (r1 * r2) [MOD r2] := hy2.trans hm2.symm
    have hmul : y ≡ cr.val % (r1 * r2) [MOD r1 * r2] := ph_crt_unique hcop h1 h2
    have hmlt : cr.val % (r1 * r2) < r1 * r2 := Nat.mod_lt _ hpos
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hylt, Nat.mod_eq_of_lt hmlt] using hmul

/-- **End-to-End Pohlig–Hellman Exact Discrete-Logarithm Recovery**:
given `P : G` of exact additive order `addOrderOf P = r1 * r2` (`Nat.Coprime r1 r2`,
`0 < r1`, `0 < r2`), target `Q = n • P` with `n < r1 * r2`, and subgroup discrete logarithms
`n1, n2` satisfying `r2 • Q = n1 • (r2 • P)` and `r1 • Q = n2 • (r1 • P)`, any canonical
CRT lift `m < r1 * r2` (`m ≡ n1 [MOD r1]`, `m ≡ n2 [MOD r2]`) satisfies `m = n`. -/
theorem ph_exact_dlog_recovery {G : Type*} [AddCommGroup G] (P Q : G)
    {r1 r2 n n1 n2 m : ℕ}
    (hord : addOrderOf P = r1 * r2)
    (hcop : Nat.Coprime r1 r2)
    (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hQ : Q = n • P) (hn : n < r1 * r2)
    (hsub1 : r2 • Q = n1 • (r2 • P))
    (hsub2 : r1 • Q = n2 • (r1 • P))
    (hm : m < r1 * r2) (hm1 : m ≡ n1 [MOD r1]) (hm2 : m ≡ n2 [MOD r2]) :
    m = n := by
  have hord1 : addOrderOf (r2 • P) = r1 := ph_proj_addOrderOf P hord hr2
  have hord2 : addOrderOf (r1 • P) = r2 := by
    have hord' : addOrderOf P = r2 * r1 := by rwa [mul_comm]
    exact ph_proj_addOrderOf P hord' hr1
  have heq1 : n • (r2 • P) = n1 • (r2 • P) := by
    calc
      n • (r2 • P) = r2 • (n • P) := by rw [← mul_nsmul', mul_comm n r2, mul_nsmul']
      _ = r2 • Q := by rw [hQ]
      _ = n1 • (r2 • P) := hsub1
  have heq2 : n • (r1 • P) = n2 • (r1 • P) := by
    calc
      n • (r1 • P) = r1 • (n • P) := by rw [← mul_nsmul', mul_comm n r1, mul_nsmul']
      _ = r1 • Q := by rw [hQ]
      _ = n2 • (r1 • P) := hsub2
  have hn1 : n ≡ n1 [MOD r1] := by
    have h := nsmul_eq_nsmul_iff_modEq.mp heq1
    rwa [hord1] at h
  have hn2 : n ≡ n2 [MOD r2] := by
    have h := nsmul_eq_nsmul_iff_modEq.mp heq2
    rwa [hord2] at h
  have hmn1 : m ≡ n [MOD r1] := hm1.trans hn1.symm
  have hmn2 : m ≡ n [MOD r2] := hm2.trans hn2.symm
  have hmn : m ≡ n [MOD r1 * r2] := ph_crt_unique hcop hmn1 hmn2
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] using hmn

/-! ## Section 3: Prime-Power `q ^ e` Hensel Digit-Extraction Step -/

/-- Prime-power Pohlig–Hellman digit extraction: if `q ^ e • P = 0` and
`n = n_prev + d * q ^ k + q ^ (k + 1) * rest` with `k < e`, then multiplying the shifted
target `n • P - n_prev • P` by `q ^ (e - 1 - k)` annihilates the higher-order tail and
projects directly onto `d • (q ^ (e - 1) • P)` inside the order-`q` subgroup. -/
theorem ph_prime_power_digit_step {G : Type*} [AddCommGroup G] (P : G)
    {q e k n n_prev d rest : ℕ}
    (hord : (q ^ e) • P = 0)
    (hk : k < e)
    (hn : n = n_prev + d * q ^ k + q ^ (k + 1) * rest) :
    q ^ (e - 1 - k) • (n • P - n_prev • P) = d • (q ^ (e - 1) • P) := by
  have hdiff : n • P - n_prev • P = (d * q ^ k) • P + (q ^ (k + 1) * rest) • P := by
    rw [hn, add_nsmul, add_nsmul]
    abel
  have hpow1 : q ^ (e - 1 - k) * q ^ k = q ^ (e - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : q ^ (e - 1 - k) * q ^ (k + 1) = q ^ e := by
    rw [← pow_add]
    congr 1
    omega
  rw [hdiff, smul_add]
  have ht1 : q ^ (e - 1 - k) • ((d * q ^ k) • P) = d • (q ^ (e - 1) • P) := by
    rw [← mul_nsmul', ← mul_nsmul']
    have hmul : q ^ (e - 1 - k) * (d * q ^ k) = d * q ^ (e - 1) := by
      calc
        q ^ (e - 1 - k) * (d * q ^ k) = d * (q ^ (e - 1 - k) * q ^ k) := by ring
        _ = d * q ^ (e - 1) := by rw [hpow1]
    rw [hmul]
  have ht2 : q ^ (e - 1 - k) • ((q ^ (k + 1) * rest) • P) = 0 := by
    rw [← mul_nsmul']
    have hmul : q ^ (e - 1 - k) * (q ^ (k + 1) * rest) = rest * q ^ e := by
      calc
        q ^ (e - 1 - k) * (q ^ (k + 1) * rest) = rest * (q ^ (e - 1 - k) * q ^ (k + 1)) := by ring
        _ = rest * q ^ e := by rw [hpow2]
    rw [hmul, mul_nsmul', hord, smul_zero]
  rw [ht1, ht2, add_zero]

end ECDLP.PohligHellman
