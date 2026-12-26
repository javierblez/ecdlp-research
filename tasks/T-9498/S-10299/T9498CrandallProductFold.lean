import Mathlib.Tactic

/-!
# T-9498 (`ECDLP.R973J0.H2`): Two-Limb Crandall Product Folding Modulo `p = M - c`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R973J0` (Wave `R973` on `T-0104`):
1. Exact reduction contract `ECDLP.R973J0.H2`: for `p M c a₀ a₁ b₀ b₁ : ℤ` with `p = M - c`,
   proves `p ∣ ((a₁ * M + a₀) * (b₁ * M + b₀) - (a₁ * b₁ * c ^ 2 + (a₁ * b₀ + a₀ * b₁) * c + a₀ * b₀))`.
2. Universal `[CommRing R]` polynomial factorization and divisibility, squaring specialization,
   Karatsuba 3-multiplication Crandall folding, degree-2 polynomial folding `q₂*M^2 + q₁*M + r₀`,
   `Int.ModEq` congruence form, exact folded magnitude bound `(B * c + M) ^ 2`, and the
   two-stage Crandall `< 2 * p` carry bound (`c^2 + 2*c < M`).
-/

namespace ECDLP.R973J0

/-- Exact reduction contract `ECDLP.R973J0.H2`: two-limb Crandall product folding modulo `p = M - c`
over `ℤ`, proved constructively via the explicit quotient `a₁ * b₁ * (M + c) + (a₁ * b₀ + a₀ * b₁)`. -/
theorem H2 {p M c a₀ a₁ b₀ b₁ : ℤ} (hp : p = M - c) :
    p ∣ ((a₁ * M + a₀) * (b₁ * M + b₀) -
      (a₁ * b₁ * c ^ 2 + (a₁ * b₀ + a₀ * b₁) * c + a₀ * b₀)) := by
  refine ⟨a₁ * b₁ * (M + c) + (a₁ * b₀ + a₀ * b₁), ?_⟩
  subst hp
  ring

/-- Universal `[CommRing R]` polynomial identity behind two-limb Crandall product folding. -/
theorem crandall_prod_fold_commRing {R : Type*} [CommRing R] (M c a₀ a₁ b₀ b₁ : R) :
    (a₁ * M + a₀) * (b₁ * M + b₀) -
      (a₁ * b₁ * c ^ 2 + (a₁ * b₀ + a₀ * b₁) * c + a₀ * b₀) =
    (M - c) * (a₁ * b₁ * (M + c) + (a₁ * b₀ + a₀ * b₁)) := by
  ring

/-- General `[CommRing R]` divisibility form of two-limb Crandall product folding. -/
theorem crandall_prod_fold_dvd_commRing {R : Type*} [CommRing R] {p M c : R}
    (hp : p = M - c) (a₀ a₁ b₀ b₁ : R) :
    p ∣ ((a₁ * M + a₀) * (b₁ * M + b₀) -
      (a₁ * b₁ * c ^ 2 + (a₁ * b₀ + a₀ * b₁) * c + a₀ * b₀)) := by
  refine ⟨a₁ * b₁ * (M + c) + (a₁ * b₀ + a₀ * b₁), ?_⟩
  subst hp
  ring

/-- Two-limb Crandall squaring folding: `(a₁ * M + a₀)^2 ≡ a₁^2 * c^2 + 2*a₁*a₀*c + a₀^2 (mod p)`. -/
theorem crandall_sq_fold {p M c a₀ a₁ : ℤ} (hp : p = M - c) :
    p ∣ ((a₁ * M + a₀) ^ 2 - (a₁ ^ 2 * c ^ 2 + 2 * a₁ * a₀ * c + a₀ ^ 2)) := by
  refine ⟨a₁ ^ 2 * (M + c) + 2 * a₁ * a₀, ?_⟩
  subst hp
  ring

/-- Karatsuba 3-multiplication two-limb Crandall folding: using `d₀ = a₀*b₀`, `d₂ = a₁*b₁`, and
`d₁ = (a₁ + a₀)*(b₁ + b₀) - d₂ - d₀` yields the exact same congruence modulo `p = M - c`. -/
theorem crandall_karatsuba_fold {p M c a₀ a₁ b₀ b₁ : ℤ} (hp : p = M - c) :
    let d₀ := a₀ * b₀
    let d₂ := a₁ * b₁
    let d₁ := (a₁ + a₀) * (b₁ + b₀) - d₂ - d₀
    p ∣ ((a₁ * M + a₀) * (b₁ * M + b₀) - (d₂ * c ^ 2 + d₁ * c + d₀)) := by
  dsimp only
  refine ⟨a₁ * b₁ * (M + c) + (a₁ * b₀ + a₀ * b₁), ?_⟩
  subst hp
  ring

/-- Degree-2 radix-`M` Crandall folding: `q₂ * M^2 + q₁ * M + r₀ ≡ q₂ * c^2 + q₁ * c + r₀ (mod p)`. -/
theorem crandall_deg2_fold {p M c q₂ q₁ r₀ : ℤ} (hp : p = M - c) :
    p ∣ ((q₂ * M ^ 2 + q₁ * M + r₀) - (q₂ * c ^ 2 + q₁ * c + r₀)) := by
  refine ⟨q₂ * (M + c) + q₁, ?_⟩
  subst hp
  ring

/-- `Int.ModEq` congruence form of two-limb Crandall product folding. -/
theorem crandall_prod_fold_modeq {p M c a₀ a₁ b₀ b₁ : ℤ} (hp : p = M - c) :
    (a₁ * M + a₀) * (b₁ * M + b₀) ≡
      a₁ * b₁ * c ^ 2 + (a₁ * b₀ + a₀ * b₁) * c + a₀ * b₀ [ZMOD p] := by
  rw [Int.modEq_iff_dvd]
  have h := H2 (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁) hp
  exact dvd_sub_comm.mp h

/-- Exact folded-value magnitude bound: if `0 ≤ a₀, b₀ < M`, `0 ≤ a₁, b₁ ≤ B`, and `0 ≤ c`,
then the folded product `a₁*b₁*c^2 + (a₁*b₀ + a₀*b₁)*c + a₀*b₀` is strictly less than `(B*c + M)^2`. -/
theorem crandall_fold_upper_bound {M c B a₀ a₁ b₀ b₁ : ℤ}
    (hc : 0 ≤ c) (ha₀ : 0 ≤ a₀) (ha₀M : a₀ < M)
    (hb₀ : 0 ≤ b₀) (hb₀M : b₀ < M) (ha₁ : 0 ≤ a₁) (ha₁B : a₁ ≤ B)
    (hb₁ : 0 ≤ b₁) (hb₁B : b₁ ≤ B) :
    0 ≤ a₁ * b₁ * c ^ 2 + (a₁ * b₀ + a₀ * b₁) * c + a₀ * b₀ ∧
    a₁ * b₁ * c ^ 2 + (a₁ * b₀ + a₀ * b₁) * c + a₀ * b₀ < (B * c + M) ^ 2 := by
  have h1 : a₁ * c + a₀ < B * c + M := by nlinarith
  have h2 : b₁ * c + b₀ < B * c + M := by nlinarith
  have h1_nn : 0 ≤ a₁ * c + a₀ := by nlinarith
  have h2_nn : 0 ≤ b₁ * c + b₀ := by nlinarith
  have hfac :
      a₁ * b₁ * c ^ 2 + (a₁ * b₀ + a₀ * b₁) * c + a₀ * b₀ =
      (a₁ * c + a₀) * (b₁ * c + b₀) := by ring
  rw [hfac]
  exact ⟨mul_nonneg h1_nn h2_nn, by nlinarith⟩

/-- Two-stage single-radix Crandall folding invariance: folding `x = q₁*M + r₁` to `y = q₁*c + r₁ = q₂*M + r₂`
and again to `z = q₂*c + r₂` preserves congruence modulo `p = M - c`. -/
theorem crandall_two_stage_dvd {p M c x q₁ r₁ q₂ r₂ : ℤ}
    (hp : p = M - c) (hx : x = q₁ * M + r₁) (hy : q₁ * c + r₁ = q₂ * M + r₂) :
    p ∣ (x - (q₂ * c + r₂)) := by
  refine ⟨q₁ + q₂, ?_⟩
  linear_combination hx + hy - (q₁ + q₂) * hp

/-- Two-stage Crandall carry bound `< 2 * p`: whenever `p = M - c` with `0 ≤ c` and `c^2 + 2*c < M`,
any two-stage folded result `z = q₂*c + r₂` with `0 ≤ q₂ ≤ c` and `0 ≤ r₂ < M` satisfies `z < 2 * p`,
so at most one final conditional subtraction by `p` produces the canonical residue in `[0, p)`. -/
theorem crandall_two_stage_lt_two_p {p M c q₂ r₂ : ℤ}
    (hp : p = M - c) (hc : 0 ≤ c) (hsmall : c ^ 2 + 2 * c < M)
    (hq₂ : q₂ ≤ c) (hr₂ : r₂ < M) :
    q₂ * c + r₂ < 2 * p := by
  nlinarith

end ECDLP.R973J0
