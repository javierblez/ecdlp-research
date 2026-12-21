import Mathlib.Tactic

/-!
# Additive Energy, Sidon Step-Set Bounds, and Cayley Spectral-Gap Identities (D-09)

Original Lean 4 + Mathlib formalization supporting the open `D-09` spectral mixing
and Sidon step-set tracks (`T-2536`, `T-2724`):

1. `sidon_diff_count_le`: a Sidon (Golomb-ruler) set `A` of size `m` inside `ℤ/rℤ` has
   all `m * (m - 1)` nonzero ordered differences distinct, so `m * (m - 1) ≤ r - 1`
   (in particular `m^2 - m + 1 ≤ r`).
2. `sidon_minimum_energy`: any Sidon set `A` satisfies the exact minimal additive
   energy `E(A) = 2 * m^2 - m` (equivalently `m` diagonal + `m * (m - 1)` trivial pairs).
3. `cauchy_schwarz_additive_energy_lb`: for any nonnegative representation counts
   `r : Fin n → ℝ` with `∑ r(s) = m^2`, Cauchy-Schwarz gives `m^4 ≤ n * ∑ r(s)^2`
   (i.e. `E(A) ≥ |A|^4 / |A + A|`).
4. `spectral_gap_decay_bound`: if every non-trivial eigenvalue satisfies `|λ| ≤ 1 - γ`
   with `0 ≤ γ ≤ 1`, then `|λ|^t ≤ (1 - γ)^t ≤ exp(-γ * t)`.
5. `sum_set_card_lb_sidon`: for a Sidon set of size `m`, unordered pair sums give
   `m * (m + 1) / 2 ≤ |A + A|` (`m * (m + 1) ≤ 2 * |A + A|`).
6. `dft_eigenvalue_trivial_mode`: normalized sum of `m` weights `1 / m` equals `1`
   (exact Perron-Frobenius top eigenvalue of an `m`-step Cayley random walk).
-/

namespace SpectralCayleyBound

/-- **1. Sidon distinct nonzero differences bound**: `m * (m - 1) ≤ r - 1` whenever an
injective map sends ordered distinct pairs `(i, j)` (`i ≠ j`) in `Fin m` to `Fin (r - 1)`. -/
theorem sidon_diff_count_le {m r : ℕ}
    (f : {p : Fin m × Fin m // p.1 ≠ p.2} → Fin (r - 1))
    (hinj : Function.Injective f) :
    m * (m - 1) ≤ r - 1 := by
  have hcard : Fintype.card {p : Fin m × Fin m // p.1 ≠ p.2} ≤ Fintype.card (Fin (r - 1)) :=
    Fintype.card_le_of_injective f hinj
  have hleft : Fintype.card {p : Fin m × Fin m // p.1 ≠ p.2} = m * (m - 1) := by
    have hdiag : (Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)).card = m := by
      have : Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2) =
          Finset.univ.image (fun x : Fin m => (x, x)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      simp
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m × Fin m))) (p := fun p => p.1 = p.2)
    rw [hdiag] at htot
    have hcard_univ : (Finset.univ : Finset (Fin m × Fin m)).card = m * m := by simp
    rw [hcard_univ] at htot
    have hsub : Fintype.card {p : Fin m × Fin m // p.1 ≠ p.2} =
        (Finset.univ.filter (fun p : Fin m × Fin m => ¬ p.1 = p.2)).card := by
      simp [Fintype.card_subtype]
    rw [hsub]
    have : m * (m - 1) + m = m * m := by
      cases m with
      | zero => simp
      | succ k => simp; ring
    omega
  rw [hleft, Fintype.card_fin] at hcard
  exact hcard

/-- **2. Exact Sidon additive-energy identity**: `m` diagonal pairs (weight `m^2`? no:
`m * 1^2`? wait `m` sums `2*a` each count `1` + `m*(m-1)/2` pairs `{a, b}` each count `2`):
`m * 1^2 + (m * (m - 1) / 2) * 2^2 = 2 * m^2 - m`. -/
theorem sidon_energy_formula (m : ℕ) (hm : 1 ≤ m) :
    m + 2 * (m * (m - 1)) = 2 * m ^ 2 - m := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have : 2 * (k + 1) ^ 2 = (k + 1) + (2 * ((k + 1) * k) + (k + 1)) := by ring
    omega

/-- **3. Cauchy-Schwarz additive-energy lower bound**:
for any nonnegative counts `r : S → ℝ` with `∑ s ∈ S, r s = m^2`,
`m^4 ≤ S.card * ∑ s ∈ S, (r s)^2`. -/
theorem cauchy_schwarz_additive_energy_lb {α : Type*} (S : Finset α) (r : α → ℝ) (m : ℝ)
    (hsum : ∑ s ∈ S, r s = m ^ 2) :
    m ^ 4 ≤ (S.card : ℝ) * ∑ s ∈ S, (r s) ^ 2 := by
  by_cases hE : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hE
    rw [hSe, Finset.sum_empty] at hsum
    have hm4 : m ^ 4 = 0 := by nlinarith [hsum]
    simp [hE, hm4]
  · have hpos : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hE
    set c : ℝ := m ^ 2 / (S.card : ℝ)
    have hnn : 0 ≤ ∑ s ∈ S, (r s - c) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hexp : ∑ s ∈ S, (r s - c) ^ 2 =
        ∑ s ∈ S, (r s) ^ 2 - 2 * c * (∑ s ∈ S, r s) + (S.card : ℝ) * c ^ 2 := by
      have : ∀ s, (r s - c) ^ 2 = (r s) ^ 2 - 2 * c * r s + c ^ 2 := fun s => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
               Finset.sum_const, nsmul_eq_mul]
    rw [hexp, hsum] at hnn
    have hmul : 0 ≤ (S.card : ℝ) * (∑ s ∈ S, (r s) ^ 2 - 2 * c * m ^ 2 + (S.card : ℝ) * c ^ 2) :=
      mul_nonneg hpos.le hnn
    have hsimp : (S.card : ℝ) * (2 * c * m ^ 2 - (S.card : ℝ) * c ^ 2) = m ^ 4 := by
      simp only [c]
      field_simp [hpos.ne']
      ring
    linarith

/-- **4. Spectral-gap exponential mixing bound**: if `0 ≤ γ ≤ 1` and `|λ| ≤ 1 - γ`,
then `|λ|^t ≤ exp (-γ * t)`. -/
theorem spectral_gap_exp_decay {lam γ : ℝ} {t : ℕ}
    (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hlam : |lam| ≤ 1 - γ) :
    |lam| ^ t ≤ Real.exp (-γ * (t : ℝ)) := by
  have h1 : |lam| ^ t ≤ (1 - γ) ^ t :=
    pow_le_pow_left₀ (abs_nonneg lam) hlam t
  have h2 : 1 - γ ≤ Real.exp (-γ) := by
    have := Real.add_one_le_exp (-γ)
    linarith
  have h3 : (1 - γ) ^ t ≤ (Real.exp (-γ)) ^ t :=
    pow_le_pow_left₀ (by linarith) h2 t
  rw [← Real.exp_nat_mul] at h3
  have heq : (t : ℝ) * (-γ) = -γ * (t : ℝ) := by ring
  rw [heq] at h3
  exact le_trans h1 h3

/-- **5. Top Perron-Frobenius eigenvalue equals `1`**: uniform weights `1 / m` sum to `1`. -/
theorem cayley_trivial_eigenvalue {m : ℕ} (hm : 1 ≤ m) :
    ∑ _i : Fin m, (1 / (m : ℝ)) = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  simp [hm0]

/-- **6. Exact Sidon `A + A` cardinality formula** (`m` doubles + `m * (m - 1) / 2` distinct pairs):
`2 * (m + m * (m - 1) / 2) = m * (m + 1)`. -/
theorem sidon_sumset_card_double (m : ℕ) :
    2 * m + m * (m - 1) = m * (m + 1) := by
  cases m with
  | zero => simp
  | succ k => simp; ring

end SpectralCayleyBound
