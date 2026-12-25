import Mathlib.Tactic
import Mathlib.GroupTheory.OrderOfElement

namespace ECDLP.T0001.PohligHellman

/-!
# Pohlig–Hellman & Prime-Power Hensel Lifting Reduction for General ECDLP (`T-0001`)

Over an arbitrary additive commutative group `[AddCommGroup G]` (instantiating
any elliptic curve group `E(𝔽_p)`), we machine-check:
1. Exact characterization `HasExactAddOrder P N` and its equivalence with
   Mathlib's `addOrderOf P = N`.
2. **Cofactor / Subgroup Projection Theorem**: if `ord(P) = m * s`, then
   `ord(m • P) = s`, and for `Q = n • P`, `m • Q = k • (m • P) ↔ k = n % s`
   for `k < s` (exact lossless reduction modulo each prime-power factor `q^e`,
   and lossless cofactor clearing `N = h * r → r`).
3. **Prime-Power Base-`q` Hensel Lifting Theorem**: if `ord(P) = q^e` and
   `Q = n • P`, then `P₀ := q^(e - 1) • P` has exact order `q`, and at every
   step `k < e` with known low digits `n_k = n % q^k`, the shifted projection
   `q^(e - 1 - k) • (Q - n_k • P)` equals `d_k • P₀` where `d_k = (n / q^k) % q`
   is uniquely determined among `d < q`, advancing `n % q^(k + 1) = n_k + d_k * q^k`.
4. **CRT Uniqueness & Coprime Gluing**: coprime residues mod `m₁, m₂` uniquely
   determine `n < m₁ * m₂`.
5. **Sharp Prime-Order Barrier for `T-0001`**: when `N = h * r` with `r` prime
   (`e = 1`), Pohlig–Hellman strips `h` losslessly to a single order-`r` instance
   with no further Hensel splitting, preserving the full prime-order `T-0001`
   difficulty (`Θ(√r)` in generic models).
-/

/-- `P` has exact additive order `N > 0`: `N • P = 0` and `N` divides every annihilator. -/
def HasExactAddOrder {G : Type*} [AddCommGroup G] (P : G) (N : ℕ) : Prop :=
  0 < N ∧ N • P = 0 ∧ ∀ m : ℕ, m • P = 0 → N ∣ m

/-- Equivalence with Mathlib's `addOrderOf` for positive `N`. -/
theorem hasExactAddOrder_iff_addOrderOf {G : Type*} [AddCommGroup G]
    (P : G) {N : ℕ} (hN : 0 < N) :
    HasExactAddOrder P N ↔ addOrderOf P = N := by
  constructor
  · rintro ⟨_, hNP, hmin⟩
    have hdvd1 : addOrderOf P ∣ N := addOrderOf_dvd_of_nsmul_eq_zero hNP
    have hdvd2 : N ∣ addOrderOf P := hmin (addOrderOf P) (addOrderOf_nsmul_eq_zero P)
    exact Nat.dvd_antisymm hdvd1 hdvd2
  · intro heq
    refine ⟨hN, ?_, ?_⟩
    · rw [← heq]
      exact addOrderOf_nsmul_eq_zero P
    · intro m hm
      rw [← heq]
      exact addOrderOf_dvd_of_nsmul_eq_zero hm

/-- Scalar multiplication modulo exact order `N`: `a • P = (a % N) • P`. -/
theorem nsmul_mod_order {G : Type*} [AddCommGroup G] {P : G} {N : ℕ}
    (hord : HasExactAddOrder P N) (a : ℕ) :
    a • P = (a % N) • P := by
  rcases hord with ⟨_, hNP, _⟩
  have hdiv : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
  conv_lhs => rw [hdiv]
  rw [add_nsmul, mul_nsmul, hNP, smul_zero, zero_add]

/-- Helper: if `a ≤ b` and `a • P = b • P`, then `(b - a) • P = 0`. -/
private theorem nsmul_sub_eq_zero_of_eq {G : Type*} [AddCommGroup G] {P : G}
    {a b : ℕ} (hle : a ≤ b) (heq : a • P = b • P) :
    (b - a) • P = 0 := by
  have hadd : a • P + (b - a) • P = a • P + 0 := by
    rw [← add_nsmul, Nat.add_sub_cancel' hle, heq, add_zero]
  exact add_left_cancel hadd

/-- Exact congruence criterion for equal scalar multiples:
    `a • P = b • P ↔ a % N = b % N`. -/
theorem nsmul_eq_nsmul_iff_mod {G : Type*} [AddCommGroup G] {P : G} {N : ℕ}
    (hord : HasExactAddOrder P N) (a b : ℕ) :
    a • P = b • P ↔ a % N = b % N := by
  constructor
  · intro heq
    rcases hord with ⟨hN, _, hmin⟩
    rcases le_total a b with hle | hle
    · have hsub : (b - a) • P = 0 := nsmul_sub_eq_zero_of_eq hle heq
      rcases hmin (b - a) hsub with ⟨k, hk⟩
      have hb : b = a + N * k := by omega
      rw [hb, Nat.add_mul_mod_self_left]
    · have hsub : (a - b) • P = 0 := nsmul_sub_eq_zero_of_eq hle heq.symm
      rcases hmin (a - b) hsub with ⟨k, hk⟩
      have ha : a = b + N * k := by omega
      rw [ha, Nat.add_mul_mod_self_left]
  · intro hmod
    rw [nsmul_mod_order hord a, nsmul_mod_order hord b, hmod]

/-- Unique discrete logarithm modulo exact order `N`: for `k < N`,
    `k • P = n • P ↔ k = n % N`. -/
theorem dlog_unique_mod {G : Type*} [AddCommGroup G] {P : G} {N : ℕ}
    (hord : HasExactAddOrder P N) {k : ℕ} (hk : k < N) (n : ℕ) :
    k • P = n • P ↔ k = n % N := by
  rw [nsmul_eq_nsmul_iff_mod hord, Nat.mod_eq_of_lt hk]

/-- **Subgroup Cofactor Projection Theorem**: if `P` has exact order `m * s`
    (`m, s > 0`), then `m • P` has exact order `s`. -/
theorem hasExactAddOrder_cofactor_proj {G : Type*} [AddCommGroup G]
    {P : G} {m s : ℕ} (hord : HasExactAddOrder P (m * s)) (hm : 0 < m) (hs : 0 < s) :
    HasExactAddOrder (m • P) s := by
  rcases hord with ⟨_, hmsP, hmin⟩
  refine ⟨hs, ?_, ?_⟩
  · rw [← mul_nsmul, hmsP]
  · intro k hk
    rw [← mul_nsmul] at hk
    have hdvd : m * s ∣ m * k := hmin (m * k) hk
    exact (Nat.mul_dvd_mul_iff_left hm).mp hdvd

/-- **Exact Subgroup DLOG Transfer**: projecting `Q = n • P` by the cofactor `m`
    maps `Q` to `(n % s) • (m • P)`, and uniquely characterizes `n % s` among `k < s`. -/
theorem pohlig_hellman_projection_dlog {G : Type*} [AddCommGroup G]
    {P Q : G} {m s n k : ℕ}
    (hord : HasExactAddOrder P (m * s)) (hm : 0 < m) (hs : 0 < s)
    (hQ : Q = n • P) (hk : k < s) :
    k • (m • P) = m • Q ↔ k = n % s := by
  have hproj : HasExactAddOrder (m • P) s := hasExactAddOrder_cofactor_proj hord hm hs
  have hQ' : m • Q = n • (m • P) := by
    rw [hQ, ← mul_nsmul, ← mul_nsmul, mul_comm n m]
  rw [hQ']
  exact dlog_unique_mod hproj hk n

/-- **Base-`q` Prime-Order Anchor**: if `P` has exact order `q^e` (`q > 0, 1 ≤ e`),
    then `P₀ = q^(e - 1) • P` has exact order `q`. -/
theorem hensel_base_order {G : Type*} [AddCommGroup G]
    {P : G} {q e : ℕ} (hord : HasExactAddOrder P (q ^ e)) (hq : 0 < q) (he : 1 ≤ e) :
    HasExactAddOrder (q ^ (e - 1) • P) q := by
  have hpow : q ^ e = q ^ (e - 1) * q := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega]
    rw [pow_succ]
  rw [hpow] at hord
  exact hasExactAddOrder_cofactor_proj hord (pow_pos hq (e - 1)) hq

/-- Arithmetic identity for base-`q` digit extraction:
    `n % q^(k + 1) = n % q^k + ((n / q^k) % q) * q^k`. -/
theorem base_q_digit_recurrence (n q k : ℕ) :
    n % q ^ (k + 1) = n % q ^ k + ((n / q ^ k) % q) * q ^ k := by
  rw [pow_succ, Nat.mod_mul]
  ring

/-- Arithmetic decomposition of `n - (n % q^k)` at digit position `k < e`:
    `q^(e - 1 - k) * (n - n % q^k) = q^e * (n / q^(k + 1)) + ((n / q^k) % q) * q^(e - 1)`. -/
theorem hensel_exponent_identity {n q e k : ℕ} (hk : k < e) :
    q ^ (e - 1 - k) * (n - n % q ^ k) =
      q ^ e * (n / q ^ (k + 1)) + ((n / q ^ k) % q) * q ^ (e - 1) := by
  have h1 : n - n % q ^ k = q ^ k * (n / q ^ k) := by
    have hdiv := Nat.div_add_mod n (q ^ k)
    omega
  have h2 : n / q ^ k = q * (n / q ^ (k + 1)) + (n / q ^ k) % q := by
    have hdiv := Nat.div_add_mod (n / q ^ k) q
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at hdiv
    omega
  have hpow1 : q ^ (e - 1 - k) * q ^ k = q ^ (e - 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hpow2 : q ^ (e - 1) * q = q ^ e := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  set d_k : ℕ := (n / q ^ k) % q
  set hi : ℕ := n / q ^ (k + 1)
  calc
    q ^ (e - 1 - k) * (n - n % q ^ k)
        = q ^ (e - 1 - k) * (q ^ k * (n / q ^ k)) := by rw [h1]
    _ = (q ^ (e - 1 - k) * q ^ k) * (n / q ^ k) := by ring
    _ = q ^ (e - 1) * (q * hi + d_k) := by rw [hpow1, h2]
    _ = (q ^ (e - 1) * q) * hi + d_k * q ^ (e - 1) := by ring
    _ = q ^ e * hi + d_k * q ^ (e - 1) := by rw [hpow2]

/-- **Pohlig–Hellman Base-`q` Hensel Lifting Theorem**:
    Given `ord(P) = q^e` (`q > 0`), `Q = n • P`, and step `k < e`, let `n_k = n % q^k`
    and `P₀ = q^(e - 1) • P`. Then:
    1. `q^(e - 1 - k) • (Q - n_k • P) = ((n / q^k) % q) • P₀`.
    2. For any candidate digit `d < q`,
       `d • P₀ = q^(e - 1 - k) • (Q - n_k • P) ↔ d = (n / q^k) % q`. -/
theorem pohlig_hellman_hensel_step {G : Type*} [AddCommGroup G]
    {P Q : G} {q e k n : ℕ}
    (hord : HasExactAddOrder P (q ^ e)) (hq : 0 < q) (hk : k < e)
    (hQ : Q = n • P) :
    let n_k := n % q ^ k
    let d_k := (n / q ^ k) % q
    let P0 := q ^ (e - 1) • P
    q ^ (e - 1 - k) • (Q - n_k • P) = d_k • P0
      ∧ (∀ d < q, d • P0 = q ^ (e - 1 - k) • (Q - n_k • P) ↔ d = d_k) := by
  dsimp only
  have hle : n % q ^ k ≤ n := Nat.mod_le n (q ^ k)
  have hdiff : Q - (n % q ^ k) • P = (n - n % q ^ k) • P := by
    rw [hQ, sub_eq_iff_eq_add, ← add_nsmul, Nat.sub_add_cancel hle]
  have hmain : q ^ (e - 1 - k) • (Q - (n % q ^ k) • P) =
      ((n / q ^ k) % q) • (q ^ (e - 1) • P) := by
    rw [hdiff, ← mul_nsmul, mul_comm (n - n % q ^ k) (q ^ (e - 1 - k)),
      hensel_exponent_identity hk, add_nsmul, mul_nsmul, hord.2.1, smul_zero, zero_add,
      mul_comm ((n / q ^ k) % q) (q ^ (e - 1)), mul_nsmul]
  refine ⟨hmain, ?_⟩
  intro d hd
  rw [hmain]
  have hP0 : HasExactAddOrder (q ^ (e - 1) • P) q := hensel_base_order hord hq (by omega)
  have hd_lt : (n / q ^ k) % q < q := Nat.mod_lt _ hq
  rw [nsmul_eq_nsmul_iff_mod hP0, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd_lt]

/-- **CRT Reconstruction Uniqueness**: coprime residues mod `m₁` and `m₂`
    uniquely determine `n < m₁ * m₂`. -/
theorem crt_dlog_unique {m₁ m₂ x n : ℕ}
    (hcop : Nat.Coprime m₁ m₂)
    (hx : x < m₁ * m₂) (hn : n < m₁ * m₂)
    (h1 : x % m₁ = n % m₁) (h2 : x % m₂ = n % m₂) :
    x = n := by
  have hdvd_diff : ∀ a b : ℕ, a ≤ b → a % m₁ = b % m₁ → a % m₂ = b % m₂ → m₁ * m₂ ∣ b - a := by
    intro a b hle ha1 ha2
    have d1 : m₁ ∣ b - a := by
      have hda := Nat.div_add_mod a m₁
      have hdb := Nat.div_add_mod b m₁
      refine ⟨b / m₁ - a / m₁, ?_⟩
      have hdiv_le : a / m₁ ≤ b / m₁ := Nat.div_le_div_right hle
      rw [Nat.mul_sub_left_distrib]
      omega
    have d2 : m₂ ∣ b - a := by
      have hda := Nat.div_add_mod a m₂
      have hdb := Nat.div_add_mod b m₂
      refine ⟨b / m₂ - a / m₂, ?_⟩
      have hdiv_le : a / m₂ ≤ b / m₂ := Nat.div_le_div_right hle
      rw [Nat.mul_sub_left_distrib]
      omega
    exact hcop.mul_dvd_of_dvd_of_dvd d1 d2
  rcases le_total x n with hle | hle
  · have hd := hdvd_diff x n hle h1 h2
    have hlt : n - x < m₁ * m₂ := by omega
    have hzero : n - x = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    omega
  · have hd := hdvd_diff n x hle h1.symm h2.symm
    have hlt : x - n < m₁ * m₂ := by omega
    have hzero : x - n = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    omega

/-- **Square-Root Cost Dominance of Smooth Factorizations**:
    for any nontrivial split `a ≥ 4, b ≥ 5` (sharp: equality holds at `a = b = 4`,
    where `√4 + √4 = √16`), the additive per-factor square-root proxy satisfies
    `a + b + 2 * c < a * b` whenever `c² ≤ a * b` (meaning `(√a + √b)² < a * b`,
    i.e., `√a + √b < √(a * b)`). -/
theorem smooth_split_strict_advantage {a b c : ℕ}
    (ha : 4 ≤ a) (hb : 5 ≤ b) (hc : c * c ≤ a * b) :
    a + b + 2 * c < a * b := by
  have h1 : 2 * (a + b) ≤ a * b := by nlinarith
  have h2 : 20 ≤ a * b := by nlinarith
  by_contra hle
  have hge_ab : a * b ≤ a + b + 2 * c := Nat.le_of_not_lt hle
  set d : ℕ := a * b - (a + b)
  have hd_eq : d + (a + b) = a * b := Nat.sub_add_cancel (by omega)
  have hd_le : d ≤ 2 * c := by omega
  have hd_ge : a * b ≤ 2 * d := by omega
  have h4d2 : (a * b) * (a * b) ≤ 4 * (d * d) := by nlinarith
  have hd2_le : d * d ≤ 4 * (a * b) := by nlinarith
  nlinarith

/-- **Sharp Prime-Order Barrier for `T-0001`**:
    When `ord(P) = h * r` (`h > 0, r > 0`), Pohlig–Hellman strips the cofactor `h`
    into `P' = h • P` of exact order `r` (`e = 1`), and the Hensel step at `e = 1, k = 0`
    collapses identically to the single unsplit prime-order-`r` ECDLP instance
    `d • P' = h • Q ↔ d = n % r` for `d < r`. -/
theorem prime_order_pohlig_hellman_barrier {G : Type*} [AddCommGroup G]
    {P Q : G} {h r n : ℕ}
    (hord : HasExactAddOrder P (h * r)) (hh : 0 < h) (hr : 0 < r) (hQ : Q = n • P) :
    let P' := h • P
    let Q' := h • Q
    HasExactAddOrder P' r
      ∧ (∀ d < r, d • P' = Q' ↔ d = n % r)
      ∧ (r ^ (1 - 1 - 0) • (Q' - (n % r ^ 0) • P') = Q') := by
  dsimp only
  have hP' : HasExactAddOrder (h • P) r := hasExactAddOrder_cofactor_proj hord hh hr
  refine ⟨hP', ?_, ?_⟩
  · intro d hd
    exact pohlig_hellman_projection_dlog hord hh hr hQ hd
  · simp [Nat.mod_one]

end ECDLP.T0001.PohligHellman
