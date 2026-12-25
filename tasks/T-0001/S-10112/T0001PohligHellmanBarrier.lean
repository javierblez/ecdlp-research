import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace ECDLP.T0001.PohligHellmanBarrier

section SubgroupOrderAndCRT

/-- Exact cofactor projection order: if `addOrderOf P = m * n` with `0 < n`, then
`addOrderOf (n • P) = m`. -/
theorem cofactor_projection_order {E : Type*} [AddCommGroup E]
    {P : E} {m n : ℕ} (hord : addOrderOf P = m * n) (hn : 0 < n) :
    addOrderOf (n • P) = m := by
  rw [addOrderOf_nsmul' P (Nat.ne_of_gt hn), hord]
  have hgcd : Nat.gcd (m * n) n = n := Nat.gcd_eq_right (dvd_mul_left n m)
  rw [hgcd]
  exact Nat.mul_div_cancel m hn

/-- Exact symmetric cofactor projection order: `addOrderOf (m • P) = n`. -/
theorem cofactor_projection_order_left {E : Type*} [AddCommGroup E]
    {P : E} {m n : ℕ} (hord : addOrderOf P = m * n) (hm : 0 < m) :
    addOrderOf (m • P) = n := by
  have hord' : addOrderOf P = n * m := by rw [hord, mul_comm]
  exact cofactor_projection_order hord' hm

/-- Pohlig-Hellman forward projection: if `Q = x • P`, then projecting by `n` and `m`
gives `n • Q = x • (n • P)` and `m • Q = x • (m • P)`. -/
theorem pohlig_hellman_crt_forward {E : Type*} [AddCommGroup E]
    {P Q : E} {m n x : ℕ} (hQ : Q = x • P) :
    n • Q = x • (n • P) ∧ m • Q = x • (m • P) := by
  subst hQ
  constructor
  · rw [← mul_nsmul, ← mul_nsmul, mul_comm]
  · rw [← mul_nsmul, ← mul_nsmul, mul_comm]

/-- Modular congruence characterization of scalar equality in `<P>`. -/
theorem nsmul_eq_iff_modeq {E : Type*} [AddCommGroup E]
    {P : E} {a b : ℕ} :
    a • P = b • P ↔ a ≡ b [MOD addOrderOf P] :=
  nsmul_eq_nsmul_iff_modEq

/-- Pohlig-Hellman converse (CRT reconstruction): if `addOrderOf P = m * n` with
`Nat.Coprime m n` (`0 < m`, `0 < n`), `Q = k • P`, `n • Q = x₁ • (n • P)`,
`m • Q = x₂ • (m • P)`, and `x` solves the CRT system `x ≡ x₁ [MOD m]`, `x ≡ x₂ [MOD n]`,
then `Q = x • P`. -/
theorem pohlig_hellman_crt_converse {E : Type*} [AddCommGroup E]
    {P Q : E} {m n k x x₁ x₂ : ℕ}
    (hord : addOrderOf P = m * n)
    (hcop : Nat.Coprime m n)
    (hm : 0 < m) (hn : 0 < n)
    (hQ : Q = k • P)
    (h1 : n • Q = x₁ • (n • P))
    (h2 : m • Q = x₂ • (m • P))
    (hcr1 : x ≡ x₁ [MOD m])
    (hcr2 : x ≡ x₂ [MOD n]) :
    Q = x • P := by
  have hord_n : addOrderOf (n • P) = m := cofactor_projection_order hord hn
  have hord_m : addOrderOf (m • P) = n := cofactor_projection_order_left hord hm
  have hk1_eq : k • (n • P) = x₁ • (n • P) := by
    rw [← (pohlig_hellman_crt_forward (m := m) (n := n) hQ).1]
    exact h1
  have hk2_eq : k • (m • P) = x₂ • (m • P) := by
    rw [← (pohlig_hellman_crt_forward (m := m) (n := n) hQ).2]
    exact h2
  have hk1 : k ≡ x₁ [MOD m] := by
    rw [← hord_n]
    exact nsmul_eq_nsmul_iff_modEq.mp hk1_eq
  have hk2 : k ≡ x₂ [MOD n] := by
    rw [← hord_m]
    exact nsmul_eq_nsmul_iff_modEq.mp hk2_eq
  have hkx_m : k ≡ x [MOD m] := hk1.trans hcr1.symm
  have hkx_n : k ≡ x [MOD n] := hk2.trans hcr2.symm
  have hkx : k ≡ x [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hkx_m, hkx_n⟩
  rw [hQ]
  exact nsmul_eq_nsmul_iff_modEq.mpr (by rw [hord]; exact hkx)

/-- Uniqueness of CRT-reconstructed discrete log modulo `m * n`. -/
theorem pohlig_hellman_crt_uniqueness {E : Type*} [AddCommGroup E]
    {P : E} {m n x y : ℕ} (hord : addOrderOf P = m * n) (hxy : x • P = y • P) :
    x ≡ y [MOD m * n] := by
  rw [← hord]
  exact nsmul_eq_nsmul_iff_modEq.mp hxy

end SubgroupOrderAndCRT

section PrimePowerHenselLifting

/-- Prime-power base-`q` least-significant-digit extraction:
if `addOrderOf P = q ^ (e + 1)` and `Q = (x₀ + q * x₁) • P`, then multiplying by `q ^ e`
kills the `q * x₁` term and isolates `x₀` in the prime-order-`q` subgroup `<(q^e) • P>`. -/
theorem prime_power_digit_extraction {E : Type*} [AddCommGroup E]
    {P Q : E} {q e x₀ x₁ : ℕ}
    (hord : addOrderOf P = q ^ (e + 1))
    (hQ : Q = (x₀ + q * x₁) • P) :
    (q ^ e) • Q = x₀ • ((q ^ e) • P) := by
  have hkill : (q ^ (e + 1)) • P = 0 := by
    rw [← hord]
    exact addOrderOf_nsmul_eq_zero P
  rw [hQ, add_nsmul, smul_add]
  have hzero : (q ^ e) • ((q * x₁) • P) = 0 := by
    rw [← mul_nsmul]
    have hmul : q * x₁ * q ^ e = q ^ (e + 1) * x₁ := by
      rw [pow_succ]
      ring
    rw [hmul, mul_nsmul, hkill, smul_zero]
  rw [hzero, add_zero, ← mul_nsmul, ← mul_nsmul, mul_comm]

/-- Prime-power Hensel descent: once digit `x₀` is known, subtracting `x₀ • P` yields
`Q - x₀ • P = x₁ • (q • P)` in the strictly smaller subgroup `<q • P>` of exact order `q ^ e`. -/
theorem prime_power_hensel_descent {E : Type*} [AddCommGroup E]
    {P Q : E} {q e x₀ x₁ : ℕ}
    (hq : 0 < q)
    (hord : addOrderOf P = q ^ (e + 1))
    (hQ : Q = (x₀ + q * x₁) • P) :
    Q - x₀ • P = x₁ • (q • P) ∧ addOrderOf (q • P) = q ^ e := by
  constructor
  · rw [hQ, add_nsmul, add_sub_cancel_left, ← mul_nsmul, mul_comm]
  · have hord' : addOrderOf P = q ^ e * q := by rw [hord, pow_succ]
    exact cofactor_projection_order hord' hq

end PrimePowerHenselLifting

section PrimeOrderIrreducibilityAndCostBarrier

/-- Prime-order irreducibility barrier: on any `T-0001` prime-order input `addOrderOf P = r`
(`r` prime), every factorization `r = m * n` is trivial (`m = 1 ∨ n = 1`), so Pohlig-Hellman
cannot split `<P>` into strictly smaller non-trivial subgroups. -/
theorem prime_order_no_nontrivial_split {E : Type*} [AddCommGroup E]
    {P : E} {r m n : ℕ} (hr : Nat.Prime r) (_hord : addOrderOf P = r) (hfac : r = m * n) :
    m = 1 ∨ n = 1 := by
  rcases hr.eq_one_or_self_of_dvd m ⟨n, hfac⟩ with rfl | rfl
  · left; rfl
  · right; nlinarith [hr.pos]

/-- Composite-order curve cofactor isolation: on a curve with order `c * r` (`r` prime,
`c > 0`), projecting by `c • (-)` yields a generator `c • P` of exact irreducible prime
order `r`, isolating the hard prime-order `T-0001` core. -/
theorem cofactor_curve_isolates_prime_core {E : Type*} [AddCommGroup E]
    {P : E} {c r : ℕ} (hord : addOrderOf P = r * c) (hc : 0 < c) (hr : Nat.Prime r) :
    addOrderOf (c • P) = r ∧ ∀ m n, addOrderOf (c • P) = m * n → m = 1 ∨ n = 1 := by
  have hsub : addOrderOf (c • P) = r := cofactor_projection_order hord hc
  refine ⟨hsub, ?_⟩
  intro m n hmn
  rw [hsub] at hmn
  exact prime_order_no_nontrivial_split hr hsub hmn

/-- Largest-prime-factor generic cost floor: if total Pohlig-Hellman work `W` includes solving
the largest prime factor `r_max ∣ N` in a generic model requiring `4 * r_max ≤ W_lpf ^ 2`
(`W_lpf ≤ W`), then `4 * r_max ≤ W ^ 2` (`W = Ω(√r_max)`). -/
theorem pohlig_hellman_lpf_cost_floor {r_max W_lpf W : ℕ}
    (hlpf : 4 * r_max ≤ W_lpf ^ 2) (hmon : W_lpf ≤ W) :
    4 * r_max ≤ W ^ 2 :=
  le_trans hlpf (Nat.pow_le_pow_left hmon 2)

/-- Smooth-order vs. prime-order separation: if `k` prime-power digit extractions each cost at
most `B` group ops (`W_smooth ≤ k * B`) while a prime-order instance of size `r` satisfies
`4 * r ≤ W_prime ^ 2`, then `4 * r * (k * B)^2 ≤ (W_prime * k * B)^2` and whenever
`4 * (k * B)^2 < 4 * r` (i.e. `k * B < √r`), strictly `W_smooth < W_prime`. -/
theorem smooth_strictly_beats_prime_generic {r k B W_smooth W_prime : ℕ}
    (hsmooth : W_smooth ≤ k * B)
    (hprime : 4 * r ≤ W_prime ^ 2)
    (hgap : (k * B) ^ 2 < r) :
    W_smooth < W_prime := by
  have h1 : W_smooth ^ 2 ≤ (k * B) ^ 2 := Nat.pow_le_pow_left hsmooth 2
  have h2 : W_smooth ^ 2 < W_prime ^ 2 := by nlinarith
  nlinarith

end PrimeOrderIrreducibilityAndCostBarrier

end ECDLP.T0001.PohligHellmanBarrier
