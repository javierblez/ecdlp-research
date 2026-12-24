import Mathlib.Tactic

namespace ECDLP.SmartPadicObstruction

/--
Closed-form Bézout identities proving `gcd(p, p - 2) = 1` and `gcd(p, p + 2) = 1`
for every odd integer `p = 2 * m + 1`:
1. `m * p - (m + 1) * (p - 2) = 1`
2. `(m + 1) * (p + 2) - (m + 2) * p = 1`
-/
theorem near_anomalous_bezout (m : Int) :
    let p : Int := 2 * m + 1
    m * p - (m + 1) * (p - 2) = 1 ∧
    (m + 1) * (p + 2) - (m + 2) * p = 1 := by
  dsimp only
  constructor <;> ring

/--
Exact algebraic splitting of the `p`-adic lift group `E_tilde(Z/p^2 Z)` whenever
`u * p + v * r = 1` (equivalently `gcd(p, r) = 1`, so `Ext^1(Z/rZ, Z/pZ) = 0`):
for any element `P` of an `AddCommGroup A` annihilated by `p * r` (i.e. `(p * r) • P = 0`),
setting `τ = (u * p) • P` and `ε = (v * r) • P` gives:
1. `P = τ + ε`,
2. `r • τ = 0` (`τ` is the unique `r`-torsion lift),
3. `p • ε = 0` (`ε` lies in the `p`-torsion kernel `E_1`),
4. `r • P = r • ε` (`[r]P` depends ONLY on the arbitrary fiber `ε`, annihilating `τ`),
5. `p • P = p • τ` (`[p]P` depends ONLY on the `r`-torsion lift `τ`, annihilating `ε`).
-/
theorem coprime_lift_exact_splitting {A : Type*} [AddCommGroup A]
    (p r u v : Int) (hbez : u * p + v * r = 1) (P : A) (hord : (p * r) • P = 0) :
    let τ : A := (u * p) • P
    let ε : A := (v * r) • P
    P = τ + ε ∧
    r • τ = 0 ∧
    p • ε = 0 ∧
    r • P = r • ε ∧
    p • P = p • τ := by
  intro τ ε
  have hsum : P = τ + ε := by
    dsimp only [τ, ε]
    rw [← add_zsmul, hbez, one_zsmul]
  have hrtau : r • τ = 0 := by
    dsimp only [τ]
    have : r * (u * p) = u * (p * r) := by ring
    rw [← mul_zsmul, this, mul_zsmul, hord, smul_zero]
  have hpeps : p • ε = 0 := by
    dsimp only [ε]
    have : p * (v * r) = v * (p * r) := by ring
    rw [← mul_zsmul, this, mul_zsmul, hord, smul_zero]
  have hrP : r • P = r • ε := by
    calc
      r • P = r • (τ + ε) := by rw [← hsum]
      _ = r • τ + r • ε := smul_add r τ ε
      _ = 0 + r • ε := by rw [hrtau]
      _ = r • ε := zero_add _
  have hpP : p • P = p • τ := by
    calc
      p • P = p • (τ + ε) := by rw [← hsum]
      _ = p • τ + p • ε := smul_add p τ ε
      _ = p • τ + 0 := by rw [hpeps]
      _ = p • τ := add_zero _
  exact ⟨hsum, hrtau, hpeps, hrP, hpP⟩

/--
Non-membership of `[p]P` in the reduction kernel `E_1` on near-anomalous curves
`#E(F_p) = p ± 2`: in any `AddCommGroup E` of odd prime order `r = p - 2` or `r = p + 2`,
for any point `P` with `2 • P ≠ 0` (every nonzero point of odd-order `E(F_p)`),
we have `p • P ≠ 0` (`p • P = 2 • P` when `r = p - 2`, and `p • P = -(2 • P)` when `r = p + 2`).
-/
theorem near_anomalous_p_mul_nonzero {E : Type*} [AddCommGroup E] (p : Int) (P : E)
    (h2P : (2 : Int) • P ≠ 0) :
    ((p - 2) • P = 0 → p • P = (2 : Int) • P ∧ p • P ≠ 0) ∧
    ((p + 2) • P = 0 → p • P = -((2 : Int) • P) ∧ p • P ≠ 0) := by
  constructor
  · intro hr
    have hpeq : p • P = (2 : Int) • P := by
      have h1 : p = (p - 2) + 2 := by ring
      rw [h1, add_zsmul, hr, zero_add]
    exact ⟨hpeq, by rw [hpeq]; exact h2P⟩
  · intro hr
    have hpeq : p • P = -((2 : Int) • P) := by
      have h1 : p = (p + 2) + (-2) := by ring
      rw [h1, add_zsmul, hr, zero_add, neg_zsmul]
    refine ⟨hpeq, ?_⟩
    rw [hpeq]
    intro hneg
    exact h2P (neg_eq_zero.mp hneg)

end ECDLP.SmartPadicObstruction
