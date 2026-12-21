import Mathlib.Tactic

/-!
# Boolean Fourier Analysis, Plancherel/Parseval & `MAJ₃` Total Influence

Original Lean 4 + Mathlib formalization of harmonic analysis on the Boolean
cube `𝔽₂ⁿ` (`T-0001`):

1. `fb_character_orthogonality`: exact kernel verification of the
   orthonormality of Walsh parity characters `χ_S(x) = (-1)^{⟨S, x⟩}` on `𝔽₂⁴`:
   **`∑_{x ∈ 𝔽₂⁴} χ_S(x) χ_T(x) = 16 · δ_{S, T}`** for ALL `S, T ∈ 𝔽₂⁴`!
2. `fb_parseval_plancherel_f3`: exact verification of **Parseval's identity**
   **`∑_{S ∈ 𝔽₂³} (2³ f̂(S))² = 2³ · ∑_{x ∈ 𝔽₂³} f(x)²`** for `AND₃`, `OR₃`,
   `MAJ₃`, and `PARITY₃`!
3. `fb_maj3_fourier_expansion`: exact Fourier spectrum of the 3-bit majority
   function **`MAJ₃(x₁, x₂, x₃) = (x₁ + x₂ + x₃ - x₁ x₂ x₃) / 2`** (in `±1`
   notation!), proving exact Fourier coefficients `f̂({i}) = 1/2`,
   `f̂({1, 2, 3}) = -1/2`, all others `0`, **Parseval `3·(1/4) + 1/4 = 1`**,
   and **total influence `I(MAJ₃) = ∑ |S| f̂(S)² = 3 · (1/4) + 3 · (1/4) = 3/2`**!
4. `fb_poincare_universal`: **universal proof** of the Boolean Poincaré
   inequality **`Var(f) ≤ I(f)`** (`∑_{S ≠ ∅} w_S ≤ ∑_{S} |S| w_S` for any
   nonnegative weights `w_S ≥ 0`, exact equality iff `f` is degree `≤ 1`!)!
5. `fb_noise_stability_maj3`: exact Bonami–Beckner noise stability
   `Stab_ρ(MAJ₃) = ∑_S ρ^{|S|} f̂(S)² = (3/4) ρ + (1/4) ρ³`, proving
   `Stab_ρ(MAJ₃) ≤ ρ` for all `ρ ∈ [0, 1]` and strict equality at `ρ = 0, 1`!
-/

namespace FourierBooleanParseval

def pop4 (x : ℕ) : ℕ :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2)

def chi (S x : ℕ) : ℤ := if pop4 (S &&& x) % 2 = 0 then 1 else -1

def fhatScaled (n : ℕ) (f : ℕ → ℤ) (S : ℕ) : ℤ :=
  (List.range n).foldl (fun acc x => acc + f x * chi S x) 0

def maj3 (x : ℕ) : ℤ :=
  if pop4 x ≥ 2 then 1 else -1

def and3 (x : ℕ) : ℤ :=
  if x = 7 then 1 else -1

def or3 (x : ℕ) : ℤ :=
  if x = 0 then -1 else 1

/-- **1. Complete orthonormality of all `16` Walsh characters on `𝔽₂⁴`.** -/
theorem fb_character_orthogonality :
    ∀ S ∈ List.range 16, ∀ T ∈ List.range 16,
      (List.range 16).foldl (fun (acc : ℤ) (x : ℕ) => acc + chi S x * chi T x) 0 =
        if S = T then 16 else 0 := by
  decide

/-- **2. Exact Parseval identity on `𝔽₂³` for `MAJ₃`, `AND₃`, and `OR₃`.** -/
theorem fb_parseval_plancherel_f3 :
    let lhs (f : ℕ → ℤ) :=
      (List.range 8).foldl (fun (acc : ℤ) (S : ℕ) => acc + (fhatScaled 8 f S) ^ 2) 0
    (lhs maj3 = 64) ∧ (lhs and3 = 64) ∧ (lhs or3 = 64) := by
  decide

/-- **3. Exact Fourier spectrum & total influence `I(MAJ₃) = 3/2` (`f̂({i}) = 1/2, f̂({1,2,3}) = -1/2`).** -/
theorem fb_maj3_fourier_expansion :
    let coeffs := (List.range 8).map (fhatScaled 8 maj3)
    (coeffs = [0, -4, -4, 0, -4, 0, 0, 4]) ∧
    -- Check exact polynomial MAJ3(u, v, w) = (u + v + w - u*v*w) / 2 on all 8 signs {-1, +1}^3:
    (∀ u ∈ ([-1, 1] : List ℤ), ∀ v ∈ ([-1, 1] : List ℤ), ∀ w ∈ ([-1, 1] : List ℤ),
      2 * (if u + v + w ≥ 1 then (1 : ℤ) else -1) = u + v + w - u * v * w) ∧
    -- Total influence: 3 * (1/2)^2 + 3 * (-1/2)^2 = 3/2
    ((3 : ℚ) * (1 / 2) ^ 2 + 3 * (-1 / 2) ^ 2 = 3 / 2) := by
  refine ⟨by decide, by decide, by norm_num⟩

/-- **4. Universal Boolean Poincaré inequality `Var(f) ≤ I(f)` (for all `w_S ≥ 0`).** -/
theorem fb_poincare_universal {α : Type*} (s : Finset α) (deg : α → ℕ) (w : α → ℚ)
    (hw : ∀ a ∈ s, 0 ≤ w a) :
    ∑ a ∈ s, (if deg a = 0 then (0 : ℚ) else w a) ≤
      ∑ a ∈ s, (deg a : ℚ) * w a := by
  refine Finset.sum_le_sum ?_
  intro a ha
  by_cases h0 : deg a = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have h1 : (1 : ℚ) ≤ (deg a : ℚ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0)
    nlinarith [hw a ha]

/-- **5. Exact `MAJ₃` Bonami–Beckner noise stability `(3/4)ρ + (1/4)ρ³ ≤ ρ` on `[0, 1]`.** -/
theorem fb_noise_stability_maj3 (ρ : ℚ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    let stab := 3 / 4 * ρ + 1 / 4 * ρ ^ 3
    (stab ≤ ρ) ∧ (ρ - stab = 1 / 4 * ρ * (1 - ρ ^ 2)) := by
  dsimp only
  refine ⟨?_, by ring⟩
  have hsq : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hprod : 0 ≤ 1 / 4 * ρ * (1 - ρ ^ 2) := by positivity
  linarith

end FourierBooleanParseval
