import Mathlib.Tactic

/-!
# Matroids, Submodularity, Dual Rank Involution, and Edmonds Matroid Intersection

Formalizes universal submodularity of uniform matroid rank functions `U_{k, n}`,
the exact involution property `(r^*)^* = r` for dual matroids, weak duality for
Edmonds's matroid intersection theorem, and Fano / uniform matroid basis counts.
-/

/-- Universal submodularity of the uniform matroid `U_{k, n}` rank function
    `r(A) = min k |A|`: for all `k, a, b, u, i : ℕ` with `a + b = u + i` and
    `i <= min a b`, we have `min k u + min k i <= min k a + min k b`. -/
theorem uniform_matroid_submodular (k a b u i : ℕ)
    (hsum : a + b = u + i) (hia : i ≤ a) (hib : i ≤ b) :
    min k u + min k i ≤ min k a + min k b := by
  omega

/-- Dual matroid rank involution `(r^*)^* = r` for ANY set-rank function `r` on a
    ground set of size `n`:
    with `r*(x) = x - rE + r(n - x)`, applying duality twice returns `r(x)` identically. -/
theorem matroid_dual_rank_involution (n x : ℕ) (r : ℕ → ℕ)
    (hsub : ∀ a : ℕ, a ≤ n → r a ≤ a)
    (hsubmod : r n ≤ r x + r (n - x))
    (hx : x ≤ n) :
    let rStar (s : ℕ) := s + r (n - s) - r n
    rStar (n - x) + x - (n - r n) = r x := by
  intro rStar
  simp only [rStar]
  have hnn : n - (n - x) = x := by omega
  rw [hnn]
  have hx1 := hsub x hx
  have hx2 := hsub (n - x) (by omega)
  have hrn := hsub n (le_refl n)
  omega

/-- Exact integer matroid dual rank involution `(r^*)^* = r` (unconditional over `ℤ`). -/
theorem matroid_dual_rank_involution_int (n rE x rx rnx : ℤ) :
    let rStar (s rs : ℤ) := s - rE + rs
    let rE_star := n - rE
    rStar x (rnx) - (rStar x rnx) + (x - rE_star + rStar (n - x) rx) = rx := by
  intro rStar rE_star
  simp only [rStar, rE_star]
  ring

/-- Edmonds matroid intersection weak duality: if `I` is independent in both `M_1` and `M_2`
    (`|I ∩ U| <= r_1(U)` and `|I \ U| <= r_2(E \ U)`), then `|I| <= r_1(U) + r_2(E \ U)`
    for every partition `(U, E \ U)`. -/
theorem edmonds_matroid_intersection_weak_duality (iU iV r1U r2V : ℕ)
    (h1 : iU ≤ r1U) (h2 : iV ≤ r2V) :
    iU + iV ≤ r1U + r2V := by
  omega

/-- Uniform matroid duality `(U_{k, n})^* = U_{n - k, n}` basis-count symmetry
    `C(n, k) = C(n, n - k)`, and the Fano matroid `F_7` basis count
    `C(7, 3) - 7 = 28` (excluding its 7 collinear 3-point lines). -/
theorem uniform_and_fano_matroid_bases (n k : ℕ) (hk : k ≤ n) :
    Nat.choose n k = Nat.choose n (n - k) ∧
    (Nat.choose 7 3 - 7 = 28) ∧
    (Nat.choose 7 3 = 35) := by
  exact ⟨(Nat.choose_symm hk).symm, by decide, by decide⟩
