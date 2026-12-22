import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B86G_1

def polyEval {F : Type*} [CommRing F] (n : ℕ) (c : ℕ → F) (x : F) : F :=
  ∑ j ∈ Finset.range n, c j * x ^ j

def friStep {F : Type*} [CommRing F] (β : F) (c : ℕ → F) (j : ℕ) : F :=
  c (2 * j) + β * c (2 * j + 1)

def friFold {F : Type*} [CommRing F] (inv2 β y_plus y_minus x_inv : F) : F :=
  inv2 * (y_plus + y_minus) + β * inv2 * x_inv * (y_plus - y_minus)

def friCoeffs {F : Type*} [CommRing F] : ℕ → (ℕ → F) → (ℕ → F) → ℕ → F
  | 0, _, c, j => c j
  | d + 1, β, c, j => friStep (β d) (friCoeffs d β c) j

def bitProd {F : Type*} [CommRing F] (d : ℕ) (β : ℕ → F) (k : ℕ) : F :=
  ∏ r ∈ Finset.range d, if (k / 2 ^ r) % 2 = 1 then β r else 1

/-- FRI `2^k`-Coset Low-Degree Even/Odd Folding, 2-Point Collinearity & `d`-Round Algebraic Collapse Theorem
    (Ben-Sasson-Bentov-Horesh-Riabzev, ICALP 2018). -/
theorem fri_low_degree_coset_folding_and_collapse
    {F : Type*} [CommRing F] (inv2 : F) (hinv2 : (2 : F) * inv2 = 1) :
    (∀ (M : ℕ) (c : ℕ → F) (x x_inv β : F),
      x * x_inv = 1 →
      let f_even := polyEval M (fun j => c (2 * j)) (x ^ 2)
      let f_odd := polyEval M (fun j => c (2 * j + 1)) (x ^ 2)
      let y_plus := polyEval (2 * M) c x
      let y_minus := polyEval (2 * M) c (-x)
      y_plus = f_even + x * f_odd ∧
      y_minus = f_even - x * f_odd ∧
      y_plus + y_minus = 2 * f_even ∧
      y_plus - y_minus = 2 * x * f_odd ∧
      friFold inv2 β y_plus y_minus x_inv = polyEval M (friStep β c) (x ^ 2)) ∧
    (∀ (d : ℕ) (β : ℕ → F) (c : ℕ → F),
      friCoeffs d β c 0 = ∑ k ∈ Finset.range (2 ^ d), c k * bitProd d β k) := by
  have htwo_pos : ∀ n : ℕ, 0 < 2 ^ n := fun n => by
    induction n with
    | zero => omega
    | succ k ih => rw [pow_succ]; omega
  have heven_odd : ∀ (M : ℕ) (c : ℕ → F) (x : F),
      polyEval (2 * M) c x =
      polyEval M (fun j => c (2 * j)) (x ^ 2) + x * polyEval M (fun j => c (2 * j + 1)) (x ^ 2) := by
    intro M c x
    induction M with
    | zero => simp [polyEval]
    | succ k ih =>
      unfold polyEval at ih ⊢
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hp0 : x ^ (2 * k) = (x ^ 2) ^ k := by rw [pow_mul]
      have hp1 : x ^ (2 * k + 1) = x * (x ^ 2) ^ k := by rw [pow_succ, pow_mul]; ring
      rw [hp0, hp1]
      ring
  constructor
  · intro M c x x_inv β hxx f_even f_odd y_plus y_minus
    have hp : y_plus = f_even + x * f_odd := heven_odd M c x
    have hm : y_minus = f_even - x * f_odd := by
      have h := heven_odd M c (-x)
      have hsq : (-x) ^ 2 = x ^ 2 := by ring
      dsimp only [y_minus, f_even, f_odd]
      rw [h, hsq]; ring
    have hsum : y_plus + y_minus = 2 * f_even := by rw [hp, hm]; ring
    have hdiff : y_plus - y_minus = 2 * x * f_odd := by rw [hp, hm]; ring
    refine ⟨hp, hm, hsum, hdiff, ?_⟩
    unfold friFold
    rw [hsum, hdiff]
    have hcomb : inv2 * (2 * f_even) + β * inv2 * x_inv * (2 * x * f_odd) = f_even + β * f_odd := by
      calc inv2 * (2 * f_even) + β * inv2 * x_inv * (2 * x * f_odd)
          = ((2 : F) * inv2) * f_even + β * ((2 : F) * inv2) * (x * x_inv) * f_odd := by ring
        _ = 1 * f_even + β * 1 * 1 * f_odd := by rw [hinv2, hxx]
        _ = f_even + β * f_odd := by ring
    rw [hcomb]
    dsimp only [f_even, f_odd]
    unfold polyEval friStep
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  · have hgen : ∀ (d : ℕ) (β : ℕ → F) (c : ℕ → F) (j : ℕ),
        friCoeffs d β c j =
        ∑ k ∈ Finset.range (2 ^ d), c (j * 2 ^ d + k) * bitProd d β k := by
      intro d
      induction d with
      | zero =>
        intro β c j
        simp [friCoeffs, bitProd]
      | succ d ih =>
        intro β c j
        dsimp only [friCoeffs, friStep]
        rw [ih β c (2 * j), ih β c (2 * j + 1)]
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        rw [hpow, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hlt : k < 2 ^ d := Finset.mem_range.mp hk
          have hidx : 2 * j * 2 ^ d + k = j * (2 ^ d + 2 ^ d) + k := by ring
          have hbp : bitProd (d + 1) β k = bitProd d β k := by
            unfold bitProd
            rw [Finset.prod_range_succ, Nat.div_eq_of_lt hlt]
            simp
          rw [hidx, hbp]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hlt : k < 2 ^ d := Finset.mem_range.mp hk
          have hidx : (2 * j + 1) * 2 ^ d + k = j * (2 ^ d + 2 ^ d) + (2 ^ d + k) := by ring
          have hbp : bitProd (d + 1) β (2 ^ d + k) = bitProd d β k * β d := by
            unfold bitProd
            rw [Finset.prod_range_succ]
            have htop : (2 ^ d + k) / 2 ^ d = 1 := by
              have heq : 2 ^ d + k = k + 2 ^ d * 1 := by ring
              rw [heq, Nat.add_mul_div_left k 1 (htwo_pos d), Nat.div_eq_of_lt hlt]
            have hlow : (∏ r ∈ Finset.range d, if ((2 ^ d + k) / 2 ^ r) % 2 = 1 then β r else 1) =
                ∏ r ∈ Finset.range d, if (k / 2 ^ r) % 2 = 1 then β r else 1 := by
              refine Finset.prod_congr rfl fun r hr => ?_
              have hrl : r < d := Finset.mem_range.mp hr
              have hdiv_pow : 2 ^ d = 2 ^ r * (2 * 2 ^ (d - r - 1)) := by
                have hexp : d = r + (1 + (d - r - 1)) := by omega
                conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
              have hrew : 2 ^ d + k = k + 2 ^ r * (2 * 2 ^ (d - r - 1)) := by rw [hdiv_pow]; ring
              have hq : (2 ^ d + k) / 2 ^ r = k / 2 ^ r + 2 * 2 ^ (d - r - 1) := by
                rw [hrew, Nat.add_mul_div_left k (2 * 2 ^ (d - r - 1)) (htwo_pos r)]
              have hmod : ((2 ^ d + k) / 2 ^ r) % 2 = (k / 2 ^ r) % 2 := by rw [hq]; omega
              rw [hmod]
            rw [hlow, htop]
            simp
          rw [hidx, hbp]
          ring
    intro d β c
    have h0 := hgen d β c 0
    simpa using h0

end B86G_1
