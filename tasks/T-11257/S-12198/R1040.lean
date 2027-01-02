import Mathlib.Tactic

/-!
# R1040: `G_6`-orbit ECDSA nonce-collision extraction, work collapse, and
`Ω(√(r/6))` single-call collapse (`ECDLP.R1040.H1`, `H2`, `H3`, `main`)

## Target family

Prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, with `b ∈ F_p^*`, prime order
`r = #E_b(F_p) > 3`, cofactor `h = 1`, order-3 endomorphism
`φ(x,y) = (β x, y)` (`β^2 + β + 1 ≡ 0 mod p`) satisfying
`φ(P) = [λ]P` (`λ^2 + λ + 1 ≡ 0 mod r`), and automorphism group
`G_6 = ⟨-1, φ⟩ = {±1, ±φ, ±φ²}` with scalar orbit
`{±1, ±λ, ±λ²}`.

## Proved chain

* `H1`: two ECDSA signing equations with a `G_6`-orbit nonce collision
  `r ∣ (k2 - ε k1)` and invertible collision determinant
  `r ∣ ((ε s2 t1 - s1 t2) dinv - 1)` extract the secret key modulo `r`.
* `H2`: from the `G_6`-quotient ECDLP floor `r - 1 ≤ 6 c W_ecdlp^2` and
  reduction work `W_ecdlp ≤ K W_col + C_ext`, derive
  `r - 1 ≤ 6 c (K W_col + C_ext)^2` and, when `C_ext ≤ K W_col`,
  `r - 1 ≤ 24 c K² W_col²`.
* `H3`: whenever `K ≤ k0`, `r - 1 ≤ 24 c k0² W_col²` and at `k0 = 1`
  (single-call collision finder) `r - 1 ≤ 24 c W_col²`, the
  `Ω(√(r/6))` collapse scale.
* `main`: composes `H1`, `H2`, and `H3`.

The quotient floor `r - 1 ≤ 6 c W_ecdlp^2` is an explicit hypothesis; the
work-conservation steps are algebraic/monotone accounting, not independent
generic-group lower bounds.  At calibration `c = 1, K = 1`, `W_col` is
bounded below by `√((r - 1)/24) = (1/2)√((r - 1)/6)`, i.e. the calibrated
`√6` order-6 Pollard-rho baseline `Θ(√((r - 1)/6))` up to constant 2.

Evidence status: **proved** algebraic extraction and work-collapse statements
(Lean 4, zero `sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1040

/-- Parameters of the prime-order `j = 0` CM curve family. -/
structure CMCurveParams where
  p : Nat
  b : Nat
  r : Nat
  k : Nat
  c : Nat
  p_prime : Nat.Prime p
  b_ne_zero : b ≠ 0
  r_prime : Nat.Prime r
  r_gt_three : 3 < r
  p_eq : p + c = 2 ^ k
  p_mod3 : p % 3 = 1
  lambda : Nat
  lambda_root : (lambda ^ 2 + lambda + 1) % r = 0

/-- The six multipliers in the `G_6` scalar orbit `{±1, ±λ, ±λ²}`. -/
def G6ScalarOrbit (lam : Int) : List Int :=
  [1, -1, lam, -lam, lam ^ 2, -(lam ^ 2)]

/-- `ECDLP.R1040.H1`: `G_6`-orbit ECDSA nonce-collision extraction. -/
theorem H1 (r eps s1 s2 t1 t2 z1 z2 k1 k2 n dinv : Int)
    (h1 : r ∣ s1 * k1 - (z1 + t1 * n))
    (h2 : r ∣ s2 * k2 - (z2 + t2 * n))
    (h3 : r ∣ k2 - eps * k1)
    (h4 : r ∣ (eps * s2 * t1 - s1 * t2) * dinv - 1) :
    r ∣ (eps * s2 * t1 - s1 * t2) * n - (s1 * z2 - eps * s2 * z1) ∧
      r ∣ (s1 * z2 - eps * s2 * z1) * dinv - n := by
  have hneg : r ∣ eps * k1 - k2 := by
    have h := dvd_neg.mpr h3
    have heq : -(k2 - eps * k1) = eps * k1 - k2 := by ring
    rwa [heq] at h
  have hterm1 : r ∣ s1 * s2 * (eps * k1 - k2) := by
    have h := dvd_mul_of_dvd_left hneg (s1 * s2)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hterm2 :
      r ∣ eps * s2 * (s1 * k1 - (z1 + t1 * n)) -
          s1 * (s2 * k2 - (z2 + t2 * n)) :=
    dvd_sub (dvd_mul_of_dvd_right h1 (eps * s2))
      (dvd_mul_of_dvd_right h2 s1)
  have hA :
      r ∣ (eps * s2 * t1 - s1 * t2) * n -
          (s1 * z2 - eps * s2 * z1) := by
    have hsub := dvd_sub hterm1 hterm2
    have heq :
        s1 * s2 * (eps * k1 - k2) -
            (eps * s2 * (s1 * k1 - (z1 + t1 * n)) -
              s1 * (s2 * k2 - (z2 + t2 * n))) =
          (eps * s2 * t1 - s1 * t2) * n -
            (s1 * z2 - eps * s2 * z1) := by ring
    rwa [heq] at hsub
  refine ⟨hA, ?_⟩
  have hprod :
      r ∣ ((eps * s2 * t1 - s1 * t2) * dinv - 1) * n :=
    dvd_mul_of_dvd_left h4 n
  have hAprod :
      r ∣ ((eps * s2 * t1 - s1 * t2) * n -
          (s1 * z2 - eps * s2 * z1)) * dinv :=
    dvd_mul_of_dvd_left hA dinv
  have hsub := dvd_sub hprod hAprod
  have heq :
      ((eps * s2 * t1 - s1 * t2) * dinv - 1) * n -
          ((eps * s2 * t1 - s1 * t2) * n -
            (s1 * z2 - eps * s2 * z1)) * dinv =
        (s1 * z2 - eps * s2 * z1) * dinv - n := by ring
  rwa [heq] at hsub

/-- `ECDLP.R1040.H2`: `G_6`-quotient work conservation. -/
theorem H2 (r c K W_col C_ext W_ecdlp : Nat)
    (hFloor : r - 1 ≤ 6 * c * W_ecdlp ^ 2)
    (hTot : W_ecdlp ≤ K * W_col + C_ext) :
    r - 1 ≤ 6 * c * (K * W_col + C_ext) ^ 2 ∧
      (C_ext ≤ K * W_col → r - 1 ≤ 24 * c * K ^ 2 * W_col ^ 2) := by
  have hSq : W_ecdlp ^ 2 ≤ (K * W_col + C_ext) ^ 2 :=
    Nat.pow_le_pow_left hTot 2
  have hMul : 6 * c * W_ecdlp ^ 2 ≤
      6 * c * (K * W_col + C_ext) ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hSq
  have hGeneral : r - 1 ≤ 6 * c * (K * W_col + C_ext) ^ 2 :=
    le_trans hFloor hMul
  have hCollapse :
      C_ext ≤ K * W_col → r - 1 ≤ 24 * c * K ^ 2 * W_col ^ 2 := by
    intro hCext
    have hSum : K * W_col + C_ext ≤ K * W_col + K * W_col :=
      Nat.add_le_add_left hCext (K * W_col)
    have hSumEq : K * W_col + K * W_col = 2 * K * W_col := by ring
    have hSumLe : K * W_col + C_ext ≤ 2 * K * W_col := by
      rwa [hSumEq] at hSum
    have hWork : W_ecdlp ≤ 2 * K * W_col := le_trans hTot hSumLe
    have hSq2 : W_ecdlp ^ 2 ≤ (2 * K * W_col) ^ 2 :=
      Nat.pow_le_pow_left hWork 2
    have hMul2 : 6 * c * W_ecdlp ^ 2 ≤
        6 * c * (2 * K * W_col) ^ 2 :=
      Nat.mul_le_mul_left (6 * c) hSq2
    have hEq : 6 * c * (2 * K * W_col) ^ 2 =
        24 * c * K ^ 2 * W_col ^ 2 := by ring
    have hFinal : r - 1 ≤ 6 * c * (2 * K * W_col) ^ 2 :=
      le_trans hFloor hMul2
    rwa [hEq] at hFinal
  exact ⟨hGeneral, hCollapse⟩

/-- `ECDLP.R1040.H3`: `Ω(√(r/6))` constant-rewind / single-call collapse. -/
theorem H3 (r c k0 K W_col : Nat)
    (hK : K ≤ k0)
    (hBound : r - 1 ≤ 24 * c * K ^ 2 * W_col ^ 2) :
    r - 1 ≤ 24 * c * k0 ^ 2 * W_col ^ 2 ∧
      (k0 = 1 → r - 1 ≤ 24 * c * W_col ^ 2) := by
  have hKsq : K ^ 2 ≤ k0 ^ 2 := Nat.pow_le_pow_left hK 2
  have hMul : 24 * c * K ^ 2 * W_col ^ 2 ≤
      24 * c * k0 ^ 2 * W_col ^ 2 := by
    have h1 : 24 * c * K ^ 2 ≤ 24 * c * k0 ^ 2 :=
      Nat.mul_le_mul_left (24 * c) hKsq
    exact Nat.mul_le_mul_right (W_col ^ 2) h1
  have hFirst : r - 1 ≤ 24 * c * k0 ^ 2 * W_col ^ 2 :=
    le_trans hBound hMul
  have hCollapse : k0 = 1 → r - 1 ≤ 24 * c * W_col ^ 2 := by
    intro hk0
    subst hk0
    simpa using hFirst
  exact ⟨hFirst, hCollapse⟩

/-- Composed `main`: `H1` extraction with the `H2`/`H3` collapse. -/
theorem main
    (r c k0 K W_col C_ext W_ecdlp : Nat)
    (hFloor : r - 1 ≤ 6 * c * W_ecdlp ^ 2)
    (hTot : W_ecdlp ≤ K * W_col + C_ext)
    (hCext : C_ext ≤ K * W_col)
    (hK : K ≤ k0)
    (rm eps s1 s2 t1 t2 z1 z2 k1 k2 n dinv : Int)
    (h1 : rm ∣ s1 * k1 - (z1 + t1 * n))
    (h2 : rm ∣ s2 * k2 - (z2 + t2 * n))
    (h3 : rm ∣ k2 - eps * k1)
    (h4 : rm ∣ (eps * s2 * t1 - s1 * t2) * dinv - 1) :
    (rm ∣ (eps * s2 * t1 - s1 * t2) * n -
        (s1 * z2 - eps * s2 * z1) ∧
      rm ∣ (s1 * z2 - eps * s2 * z1) * dinv - n) ∧
    (r - 1 ≤ 24 * c * k0 ^ 2 * W_col ^ 2 ∧
      (k0 = 1 → r - 1 ≤ 24 * c * W_col ^ 2)) := by
  have hext := H1 rm eps s1 s2 t1 t2 z1 z2 k1 k2 n dinv h1 h2 h3 h4
  have hH2 := (H2 r c K W_col C_ext W_ecdlp hFloor hTot).2 hCext
  have hH3 := H3 r c k0 K W_col hK hH2
  exact ⟨hext, hH3⟩

end R1040
end ECDLP
