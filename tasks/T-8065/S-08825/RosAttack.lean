import Mathlib

/-!
# Blind-Schnorr.3: Benhamouda–Lepoint–Loss–Orrù–Raykova (EUROCRYPT 2021) Polynomial-Time ROS Attack

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) proving:

1. `binary_expansion_exact`: for any `ℓ` and `D < 2 ^ ℓ`, the bit extraction
   `bitOf D i = (D / 2 ^ i) % 2` satisfies `∑ i : Fin ℓ, bitOf D i * 2 ^ i.val = D`.
2. `ros_binary_challenge_synthesis`: for any prime `r < 2 ^ ℓ` and any `ℓ` pairs
   of distinct challenges `c₀ i ≠ c₁ i` in `ZMod r`, defining
   `ρ i = (2 ^ i.val : ZMod r) * (c₁ i - c₀ i)⁻¹`, `C₀ = ∑ i, ρ i * c₀ i`,
   `D = (c_star - C₀).val`, and `b i = bitOf D i.val`, the linear combination
   `∑ i, ρ i * (if b i = 1 then c₁ i else c₀ i)` equals `c_star` identically.
3. `ros_ell_plus_one_forgery`: combining `ros_binary_challenge_synthesis` with
   `ℓ` concurrent valid Blind Schnorr signing sessions `(R i, c_chosen i, s i)`,
   proves that ALL `ℓ` unblinded signatures verify AND the `(ℓ + 1)`-st forged
   signature `(R_star = ∑ i, ρ i • R i, c_star, s_star = ∑ i, ρ i * s i)` ALSO
   satisfies the Schnorr verification equation `s_star • G = R_star + c_star • PK`.
4. `ros_16bit_curve_params`: concrete kernel certification of the inline 16-bit
   prime-order curve (`p = 50021`, `a = 3`, `b = 6`, `r = 49613`, `2^15 < r < 2^16`,
   non-zero discriminant, and generator `G = (2, 22716)` on curve).
-/

namespace RosAttack

/-- Extract bit `i` of natural number `D`: `(D / 2^i) % 2 ∈ {0, 1}`. -/
def bitOf (D i : ℕ) : ℕ :=
  (D / 2 ^ i) % 2

/-- **Binary expansion exactness**: for all `D < 2 ^ ℓ`,
`∑ i : Fin ℓ, bitOf D i.val * 2 ^ i.val = D`. -/
theorem binary_expansion_exact :
    ∀ (ℓ D : ℕ), D < 2 ^ ℓ →
      (∑ i : Fin ℓ, bitOf D i.val * 2 ^ i.val) = D
  | 0, D, hD => by
      simp at hD ⊢
      omega
  | ℓ + 1, D, hD => by
      rw [Fin.sum_univ_succ]
      have h0 : bitOf D 0 * 2 ^ 0 = D % 2 := by
        simp [bitOf]
      have hrest : ∀ i : Fin ℓ,
          bitOf D (i.succ.val) * 2 ^ (i.succ.val) =
            2 * (bitOf (D / 2) i.val * 2 ^ i.val) := by
        intro i
        have hb : bitOf D (i.val + 1) = bitOf (D / 2) i.val := by
          simp only [bitOf, pow_succ', Nat.div_div_eq_div_mul]
        change bitOf D (i.val + 1) * 2 ^ (i.val + 1) = _
        rw [hb, pow_succ']
        ring
      have hdiv : D / 2 < 2 ^ ℓ := by
        have h2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ']
        omega
      have ih := binary_expansion_exact ℓ (D / 2) hdiv
      rw [Fin.val_zero, h0]
      simp_rw [hrest, ← Finset.mul_sum, ih]
      omega

section BllorRos

variable {r : ℕ} [Fact r.Prime]

/-- **BLLOR (EUROCRYPT 2021) polynomial-time ROS binary challenge synthesis**:
given `r < 2 ^ ℓ` and `ℓ` pairs `(c₀ i, c₁ i)` with `c₁ i ≠ c₀ i` in `ZMod r`,
setting `ρ i = (2 ^ i.val : ZMod r) * (c₁ i - c₀ i)⁻¹` and reading off the
binary bits `b i = bitOf (c_star - ∑ i, ρ i * c₀ i).val i.val` yields
`∑ i : Fin ℓ, ρ i * (if b i = 1 then c₁ i else c₀ i) = c_star`. -/
theorem ros_binary_challenge_synthesis {ℓ : ℕ} (hr : r < 2 ^ ℓ)
    (c₀ c₁ : Fin ℓ → ZMod r)
    (hdiff : ∀ i : Fin ℓ, c₁ i ≠ c₀ i)
    (c_star : ZMod r) :
    let ρ : Fin ℓ → ZMod r := fun i => ((2 ^ i.val : ℕ) : ZMod r) * (c₁ i - c₀ i)⁻¹
    let C₀ : ZMod r := ∑ i : Fin ℓ, ρ i * c₀ i
    let D : ℕ := (c_star - C₀).val
    let c_chosen : Fin ℓ → ZMod r := fun i => if bitOf D i.val = 1 then c₁ i else c₀ i
    (∑ i : Fin ℓ, ρ i * c_chosen i) = c_star := by
  intro ρ C₀ D c_chosen
  have hD_lt : D < 2 ^ ℓ := lt_trans (ZMod.val_lt (c_star - C₀)) hr
  have hterm : ∀ i : Fin ℓ,
      ρ i * c_chosen i = ρ i * c₀ i + ((bitOf D i.val * 2 ^ i.val : ℕ) : ZMod r) := by
    intro i
    have hne : c₁ i - c₀ i ≠ 0 := sub_ne_zero.mpr (hdiff i)
    have hbit : bitOf D i.val = 0 ∨ bitOf D i.val = 1 := by
      unfold bitOf
      omega
    rcases hbit with hb0 | hb1
    · simp only [c_chosen, hb0, zero_ne_one, ↓reduceIte, zero_mul, Nat.cast_zero, add_zero]
    · simp only [c_chosen, hb1, ↓reduceIte, one_mul]
      have hmul : ρ i * (c₁ i - c₀ i) = ((2 ^ i.val : ℕ) : ZMod r) := by
        dsimp only [ρ]
        rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      calc
        ρ i * c₁ i = ρ i * c₀ i + ρ i * (c₁ i - c₀ i) := by ring
        _ = ρ i * c₀ i + ((2 ^ i.val : ℕ) : ZMod r) := by rw [hmul]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hsum_nat :
      (∑ i : Fin ℓ, ((bitOf D i.val * 2 ^ i.val : ℕ) : ZMod r)) = (D : ZMod r) := by
    rw [← Nat.cast_sum, binary_expansion_exact ℓ D hD_lt]
  rw [hsum_nat]
  have hD_cast : (D : ZMod r) = c_star - C₀ := ZMod.natCast_zmod_val (c_star - C₀)
  rw [hD_cast]
  change C₀ + (c_star - C₀) = c_star
  ring

/-- **Complete `(ℓ + 1)`-for-`ℓ` parallel Blind Schnorr ROS forgery theorem**:
using `ℓ` concurrent Blind Schnorr oracle sessions `(R i, c_chosen i, s i)`
satisfying `(s i) • G = R i + (c_chosen i) • PK`, where `c_chosen i = c'_i + β_i`
is chosen by the BLLOR binary expansion above:
1. All `ℓ` unblinded signatures `(R'_i = R i + α_i • G + β_i • PK, c'_i, s'_i = s i + α_i)`
   pass standard Schnorr verification `(s'_i) • G = R'_i + c'_i • PK`; AND
2. The `(ℓ + 1)`-st forged signature `(R_star = ∑ i, ρ i • R i, c_star, s_star = ∑ i, ρ i * s i)`
   ALSO passes standard Schnorr verification `s_star • G = R_star + c_star • PK`. -/
theorem ros_ell_plus_one_forgery {ℓ : ℕ} {E : Type*}
    [AddCommGroup E] [Module (ZMod r) E]
    (hr : r < 2 ^ ℓ)
    (G PK : E)
    (R : Fin ℓ → E)
    (c₀ c₁ : Fin ℓ → ZMod r)
    (hdiff : ∀ i : Fin ℓ, c₁ i ≠ c₀ i)
    (c_star : ZMod r)
    (α β c' s : Fin ℓ → ZMod r)
    (hc_link : ∀ i : Fin ℓ,
      let ρ : Fin ℓ → ZMod r := fun j => ((2 ^ j.val : ℕ) : ZMod r) * (c₁ j - c₀ j)⁻¹
      let D : ℕ := (c_star - ∑ j : Fin ℓ, ρ j * c₀ j).val
      c' i + β i = (if bitOf D i.val = 1 then c₁ i else c₀ i))
    (hsess : ∀ i : Fin ℓ,
      let ρ : Fin ℓ → ZMod r := fun j => ((2 ^ j.val : ℕ) : ZMod r) * (c₁ j - c₀ j)⁻¹
      let D : ℕ := (c_star - ∑ j : Fin ℓ, ρ j * c₀ j).val
      (s i) • G = R i + (if bitOf D i.val = 1 then c₁ i else c₀ i) • PK) :
    let ρ : Fin ℓ → ZMod r := fun j => ((2 ^ j.val : ℕ) : ZMod r) * (c₁ j - c₀ j)⁻¹
    (∀ i : Fin ℓ, (s i + α i) • G = (R i + (α i) • G + (β i) • PK) + (c' i) • PK) ∧
    (∑ i : Fin ℓ, ρ i * s i) • G = (∑ i : Fin ℓ, ρ i • R i) + c_star • PK := by
  intro ρ
  let C₀ : ZMod r := ∑ j : Fin ℓ, ρ j * c₀ j
  let D : ℕ := (c_star - C₀).val
  let c_chosen : Fin ℓ → ZMod r := fun i => if bitOf D i.val = 1 then c₁ i else c₀ i
  constructor
  · intro i
    rw [add_smul, hsess i, ← hc_link i, add_smul]
    abel
  · have hros : (∑ i : Fin ℓ, ρ i * c_chosen i) = c_star :=
      ros_binary_challenge_synthesis hr c₀ c₁ hdiff c_star
    rw [← hros, Finset.sum_smul, Finset.sum_smul]
    have hterm : ∀ i : Fin ℓ,
        (ρ i * s i) • G = ρ i • R i + (ρ i * c_chosen i) • PK := by
      intro i
      have hs_i : (s i) • G = R i + (c_chosen i) • PK := hsess i
      rw [mul_smul, hs_i, smul_add, ← mul_smul]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]

end BllorRos

section ConcreteCurve

/-- Concrete certification of the inline 16-bit general prime-order curve used
in `verify_t8065.py`: `p = 50021`, `a = 3`, `b = 6`, `r = 49613`, `G = (2, 22716)`. -/
theorem ros_16bit_curve_params :
    let p : ℤ := 50021
    let a : ℤ := 3
    let b : ℤ := 6
    let r : ℕ := 49613
    let gx : ℤ := 2
    let gy : ℤ := 22716
    2 ^ 15 < r ∧ r < 2 ^ 16 ∧
    (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0 ∧
    (gy ^ 2 - (gx ^ 3 + a * gx + b)) % p = 0 := by
  decide

end ConcreteCurve

end RosAttack
