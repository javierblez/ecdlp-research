import Mathlib.Tactic

/-!
# Toom-Cook, Pohlig-Hellman, Baby-Step Giant-Step, and Kyber/MLWE Identities

Five fast-multiplication, discrete-logarithm, and post-quantum-crypto theorems:
1. Toom-Cook 2-way (Karatsuba) 3-product polynomial multiplication identity.
2. Pohlig-Hellman CRT index reconstruction congruence check.
3. Baby-step giant-step index decomposition x = i * m + j bounds and uniqueness.
4. Coppersmith small-root monic quadratic shift identity.
5. Kyber/MLWE decryption noise margin: rounding recovers m when |e| < q / 4.
-/

namespace J0ToomCookPohligHellmanBabyStepCoppersmith

/-- Karatsuba/Toom-2 polynomial product uses 3 multiplications instead of 4. -/
theorem toom2_karatsuba_identity {R : Type*} [CommRing R] (a0 a1 b0 b1 x : R) :
    let p0 := a0 * b0
    let p1 := a1 * b1
    let p2 := (a0 + a1) * (b0 + b1)
    (a0 + a1 * x) * (b0 + b1 * x) = p0 + (p2 - p0 - p1) * x + p1 * x ^ 2 := by
  dsimp only
  ring

/-- Pohlig-Hellman / Garner 2-factor CRT uniqueness modulo coprime pair (p, q). -/
theorem pohlig_hellman_crt_step (x y p q : ℕ) (hcop : Nat.Coprime p q)
    (hp : x ≡ y [MOD p]) (hq : x ≡ y [MOD q]) :
    x ≡ y [MOD p * q] :=
  (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp, hq⟩

/-- Baby-step giant-step division identity x = i * m + j uniquely recovers (i, j). -/
theorem bsgs_index_unique (m i1 j1 i2 j2 : ℕ) (hj1 : j1 < m) (hj2 : j2 < m)
    (heq : i1 * m + j1 = i2 * m + j2) : i1 = i2 ∧ j1 = j2 := by
  have hi : i1 = i2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : (i1 + 1) * m ≤ i2 * m := Nat.mul_le_mul_right m hlt
      rw [Nat.add_one_mul] at hmul
      omega
    · have hmul : (i2 + 1) * m ≤ i1 * m := Nat.mul_le_mul_right m hgt
      rw [Nat.add_one_mul] at hmul
      omega
  subst hi
  exact ⟨rfl, by omega⟩

/-- Coppersmith small-root scaling shift f(X*x) expands cleanly over any CommRing. -/
theorem coppersmith_monic_shift {R : Type*} [CommRing R] (a b x X : R) :
    (X * x) ^ 2 + a * (X * x) + b = X ^ 2 * x ^ 2 + (a * X) * x + b := by
  ring

/-- Kyber/MLWE rounding margin: |v - m * (q/2)| < q/4 stays strictly closer to m than 1-m. -/
theorem kyber_noise_margin_correct {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q e : K) (hq : 0 < q) (he : |e| < q / 4) :
    |e| < |q / 2 - e| := by
  have h1 : e < q / 4 := (abs_lt.mp he).2
  have h2 : -(q / 4) < e := (abs_lt.mp he).1
  rw [abs_of_pos (by linarith : 0 < q / 2 - e)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end J0ToomCookPohligHellmanBabyStepCoppersmith
