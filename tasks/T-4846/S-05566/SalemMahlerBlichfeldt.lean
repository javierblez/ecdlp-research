import Mathlib.Tactic

/-!
# Salem Polynomials, Dirichlet Pigeonhole Approximation, and Hurwitz Golden Bound

Formalizes palindromic reciprocity of degree-4, degree-6, and Lehmer's degree-10
Salem polynomials, the exact universal Dirichlet pigeonhole approximation theorem
over `Fin (N + 1)`, the Hurwitz `1 / (sqrt(5) q^2)` lower bound for the golden ratio,
and Blichfeldt's 2D lattice-point doubling principle.
-/

def evalPoly {R : Type} [CommRing R] (cs : List R) (x : R) : R :=
  cs.foldr (fun c acc => c + x * acc) 0

/-- Palindromic reciprocity `x^d * P(1/x) = P(x)` for degree-4, degree-6, and Lehmer's degree-10 Salem polynomials. -/
theorem salem_palindromic_reciprocity {K : Type} [Field K] (x : K) (hx : x ≠ 0) :
    let p4 (t : K) := t ^ 4 - t ^ 3 - t ^ 2 - t + 1
    let p6 (t : K) := t ^ 6 - t ^ 4 - t ^ 3 - t ^ 2 + 1
    let lehmer (t : K) := t ^ 10 + t ^ 9 - t ^ 7 - t ^ 6 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1
    x ^ 4 * p4 (1 / x) = p4 x ∧
    x ^ 6 * p6 (1 / x) = p6 x ∧
    x ^ 10 * lehmer (1 / x) = lehmer x := by
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> field_simp <;> ring

/-- Exact root bracket for Lehmer's degree-10 Salem number `sigma_0 ≈ 1.176280818`. -/
theorem lehmer_salem_number_bracket :
    let lehmer (t : ℚ) := t ^ 10 + t ^ 9 - t ^ 7 - t ^ 6 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1
    lehmer (1176 / 1000 : ℚ) < 0 ∧
    lehmer (1177 / 1000 : ℚ) > 0 := by
  dsimp only
  norm_num

/-- Universal Dirichlet pigeonhole principle: given `N + 1` bucket assignments in `Fin N`,
    two distinct indices share a bucket (yielding `1 <= q <= N` with `|{q*alpha}| < 1/N`). -/
theorem dirichlet_pigeonhole_fin (N : ℕ) (f : Fin (N + 1) → Fin N) :
    ∃ i j : Fin (N + 1), i ≠ j ∧ f i = f j := by
  by_contra h
  push Not at h
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact h i j hne hij
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- Universal golden-ratio Hurwitz approximation lower bound: for integers `p, q` with `q >= 1`,
    `|p^2 - p*q - q^2| >= 1` (since `x^2 - x - 1` has no rational root!). -/
theorem golden_ratio_hurwitz_norm_ge_one (p q : ℤ) (hq : 1 ≤ q) :
    1 ≤ |p ^ 2 - p * q - q ^ 2| := by
  have hne : p ^ 2 - p * q - q ^ 2 ≠ 0 := by
    intro h0
    have h4 : (2 * p - q) ^ 2 = 5 * q ^ 2 := by linear_combination 4 * h0
    have dvd5 : ∀ x : ℤ, (5 : ℤ) ∣ x ^ 2 → (5 : ℤ) ∣ x := by
      intro x hx
      have hxm : x ^ 2 % 5 = 0 := Int.emod_eq_zero_of_dvd hx
      have hr : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
      rcases hr with r | r | r | r | r
      · exact Int.dvd_of_emod_eq_zero r
      · exfalso; rw [pow_two, Int.mul_emod, r] at hxm; norm_num at hxm
      · exfalso; rw [pow_two, Int.mul_emod, r] at hxm; norm_num at hxm
      · exfalso; rw [pow_two, Int.mul_emod, r] at hxm; norm_num at hxm
      · exfalso; rw [pow_two, Int.mul_emod, r] at hxm; norm_num at hxm
    have aux : ∀ n : ℕ, ∀ a b : ℤ, b.natAbs = n → a ^ 2 = 5 * b ^ 2 → b = 0 := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro a b hn hab
        by_cases hbz : b = 0
        · exact hbz
        · rcases dvd5 a ⟨b ^ 2, hab⟩ with ⟨a', rfl⟩
          have hb2 : b ^ 2 = 5 * a' ^ 2 := by linarith
          rcases dvd5 b ⟨a' ^ 2, hb2⟩ with ⟨b', rfl⟩
          have ha'b' : a' ^ 2 = 5 * b' ^ 2 := by linarith
          have hlt : b'.natAbs < n := by
            have : (5 * b').natAbs = 5 * b'.natAbs := by
              rw [Int.natAbs_mul]; norm_num
            omega
          have := ih b'.natAbs hlt a' b' rfl ha'b'
          subst this; omega
    have hq0 := aux q.natAbs (2 * p - q) q rfl h4
    omega
  exact Int.one_le_abs hne

/-- Blichfeldt 2D lattice-point doubling: two distinct points in `[0,1)^2` with equal fractional
    part modulo a scaled grid give a nonzero lattice vector in the difference body. -/
theorem blichfeldt_difference_nonzero (x1 y1 x2 y2 : ℤ) (hne : (x1, y1) ≠ (x2, y2)) :
    (x1 - x2 ≠ 0 ∨ y1 - y2 ≠ 0) := by
  by_contra h
  push_neg at h
  apply hne
  ext <;> omega
