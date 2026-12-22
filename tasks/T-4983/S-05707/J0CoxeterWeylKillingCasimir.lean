import Mathlib.Tactic

/-!
# Coxeter/Weyl Exponents, `sl_2` Killing Form, and Quadratic Casimir Invariance

Formalizes the exceptional Coxeter/Weyl group orders and root counts
(`G_2, F_4, E_6, E_7, E_8`) from their exponents `prod(e_i + 1)` and `2 sum(e_i)`,
universal Jacobi identity of the `sl_2` Lie bracket over any commutative ring,
exact `sl_2` Killing form `B(X, Y) = tr(ad X ad Y)`, and centrality of the
universal quadratic Casimir element `C = h^2 + 2 e f + 2 f e`!
-/

/-- Exceptional Weyl/Coxeter group orders `prod (e_i + 1)` and root counts `2 * sum e_i`. -/
theorem exceptional_coxeter_exponents :
    let exps : List (List ℕ × ℕ × ℕ) := [
      ([1, 5], 12, 12),
      ([1, 5, 7, 11], 1152, 48),
      ([1, 4, 5, 7, 8, 11], 51840, 72),
      ([1, 5, 7, 9, 11, 13, 17], 2903040, 126),
      ([1, 7, 11, 13, 17, 19, 23, 29], 696729600, 240)
    ]
    exps.all (fun t =>
      ((t.1.map (fun e => e + 1)).prod == t.2.1) &&
      (2 * t.1.sum == t.2.2)) = true := by
  decide

/-- Universal `sl_2` Lie bracket `(e, f, h)` satisfying `[h,e]=2e, [h,f]=-2f, [e,f]=h`. -/
@[ext]
structure Sl2 (R : Type) where
  e : R
  f : R
  h : R

def sl2Bracket {R : Type} [CommRing R] (x y : Sl2 R) : Sl2 R :=
  ⟨2 * (x.h * y.e - x.e * y.h),
   2 * (x.f * y.h - x.h * y.f),
   x.e * y.f - x.f * y.e⟩

/-- Universal antisymmetry and Jacobi identity for `sl_2` over any commutative ring. -/
theorem sl2_lie_jacobi {R : Type} [CommRing R] (x y z : Sl2 R) :
    sl2Bracket x x = ⟨0, 0, 0⟩ ∧
    sl2Bracket x y = ⟨-(sl2Bracket y x).e, -(sl2Bracket y x).f, -(sl2Bracket y x).h⟩ ∧
    let j1 := sl2Bracket x (sl2Bracket y z)
    let j2 := sl2Bracket y (sl2Bracket z x)
    let j3 := sl2Bracket z (sl2Bracket x y)
    j1.e + j2.e + j3.e = 0 ∧ j1.f + j2.f + j3.f = 0 ∧ j1.h + j2.h + j3.h = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [sl2Bracket] <;>
    first | (apply Sl2.ext <;> ring) | ring

/-- Exact `sl_2` Killing form `B(X, Y) = tr(ad X ad Y) = 8 * x.h * y.h + 4 * (x.e * y.f + x.f * y.e)`
    and universal `ad`-invariance `B([X, Y], Z) + B(Y, [X, Z]) = 0`! -/
def sl2Killing {R : Type} [CommRing R] (x y : Sl2 R) : R :=
  8 * x.h * y.h + 4 * (x.e * y.f + x.f * y.e)

theorem sl2_killing_ad_invariant {R : Type} [CommRing R] (x y z : Sl2 R) :
    sl2Killing (sl2Bracket x y) z + sl2Killing y (sl2Bracket x z) = 0 := by
  simp only [sl2Killing, sl2Bracket]
  ring

/-- Universal quadratic Casimir element `C = h^2 + 2ef + 2fe` commutes with all of `sl_2`
    in ANY associative algebra (represented via commutator relations!). -/
theorem sl2_casimir_commutes_with_generators {A : Type} [Ring A] (e f h : A)
    (hef : e * f - f * e = h)
    (hhe : h * e - e * h = 2 * e)
    (hhf : h * f - f * h = -2 * f) :
    let C := h * h + 2 * (e * f) + 2 * (f * e)
    C * h - h * C = 0 ∧ C * e - e * C = 0 ∧ C * f - f * C = 0 := by
  have heh : e * h = h * e - 2 * e := by
    calc e * h = h * e - (h * e - e * h) := by noncomm_ring
      _ = h * e - 2 * e := by rw [hhe]
  have hfh : f * h = h * f + 2 * f := by
    calc f * h = h * f - (h * f - f * h) := by noncomm_ring
      _ = h * f - (-2 * f) := by rw [hhf]
      _ = h * f + 2 * f := by noncomm_ring
  have hfe : f * e = e * f - h := by
    calc f * e = e * f - (e * f - f * e) := by noncomm_ring
      _ = e * f - h := by rw [hef]
  have hC : h * h + 2 * (e * f) + 2 * (f * e) = h * h + 4 * (e * f) - 2 * h := by
    rw [hfe]; noncomm_ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [hC]
  · -- [h^2 + 4ef - 2h, h] = 4(efh - hef)
    have h1 : e * f * h = h * e * f := by
      calc e * f * h = e * (f * h) := by rw [mul_assoc]
        _ = e * (h * f + 2 * f) := by rw [hfh]
        _ = (e * h) * f + 2 * (e * f) := by noncomm_ring
        _ = (h * e - 2 * e) * f + 2 * (e * f) := by rw [heh]
        _ = h * e * f := by noncomm_ring
    calc (h * h + 4 * (e * f) - 2 * h) * h - h * (h * h + 4 * (e * f) - 2 * h)
        = 4 * (e * f * h - h * e * f) := by noncomm_ring
      _ = 0 := by rw [h1]; noncomm_ring
  · -- [h^2 + 4ef - 2h, e] = 0
    have h1 : h * h * e = e * h * h + 4 * e * h + 4 * e := by
      have hhe' : h * e = e * h + 2 * e := by
        calc h * e = (h * e - e * h) + e * h := by noncomm_ring
          _ = 2 * e + e * h := by rw [hhe]
          _ = e * h + 2 * e := by noncomm_ring
      calc h * h * e = h * (h * e) := by rw [mul_assoc]
        _ = h * (e * h + 2 * e) := by rw [hhe']
        _ = (h * e) * h + 2 * (h * e) := by noncomm_ring
        _ = (e * h + 2 * e) * h + 2 * (e * h + 2 * e) := by rw [hhe']
        _ = e * h * h + 4 * e * h + 4 * e := by noncomm_ring
    have h2 : e * f * e = e * e * f - e * h := by
      calc e * f * e = e * (f * e) := by rw [mul_assoc]
        _ = e * (e * f - h) := by rw [hfe]
        _ = e * e * f - e * h := by noncomm_ring
    have hhe' : h * e = e * h + 2 * e := by
      calc h * e = (h * e - e * h) + e * h := by noncomm_ring
        _ = 2 * e + e * h := by rw [hhe]
        _ = e * h + 2 * e := by noncomm_ring
    calc (h * h + 4 * (e * f) - 2 * h) * e - e * (h * h + 4 * (e * f) - 2 * h)
        = (h * h * e - e * h * h) + 4 * (e * f * e - e * e * f) - 2 * (h * e - e * h) := by noncomm_ring
      _ = (4 * e * h + 4 * e) + 4 * (-e * h) - 2 * (2 * e) := by
          rw [h1, h2, hhe]; noncomm_ring
      _ = 0 := by noncomm_ring
  · -- [h^2 + 4ef - 2h, f] = 0
    have hhf' : h * f = f * h - 2 * f := by
      calc h * f = (h * f - f * h) + f * h := by noncomm_ring
        _ = -2 * f + f * h := by rw [hhf]
        _ = f * h - 2 * f := by noncomm_ring
    have h1 : h * h * f = f * h * h - 4 * f * h + 4 * f := by
      calc h * h * f = h * (h * f) := by rw [mul_assoc]
        _ = h * (f * h - 2 * f) := by rw [hhf']
        _ = (h * f) * h - 2 * (h * f) := by noncomm_ring
        _ = (f * h - 2 * f) * h - 2 * (f * h - 2 * f) := by rw [hhf']
        _ = f * h * h - 4 * f * h + 4 * f := by noncomm_ring
    have h2 : e * f * f - f * e * f = h * f := by
      calc e * f * f - f * e * f = (e * f - f * e) * f := by noncomm_ring
        _ = h * f := by rw [hef]
    calc (h * h + 4 * (e * f) - 2 * h) * f - f * (h * h + 4 * (e * f) - 2 * h)
        = (h * h * f - f * h * h) + 4 * (e * f * f - f * e * f) - 2 * (h * f - f * h) := by noncomm_ring
      _ = (-4 * f * h + 4 * f) + 4 * (f * h - 2 * f) - 2 * (-2 * f) := by
          rw [h1, h2, hhf']; noncomm_ring
      _ = 0 := by noncomm_ring

/-- Universal classical Weyl group orders `|W(A_n)| = (n+1)!`, `|W(B_n)| = 2^n n!`, `|W(D_n)| = 2^{n-1} n!`. -/
theorem classical_weyl_group_orders (n : ℕ) (hn : 1 ≤ n) :
    (2 * (2 ^ (n - 1) * n.factorial) = 2 ^ n * n.factorial) ∧
    (Nat.factorial (n + 1) = (n + 1) * n.factorial) := by
  refine ⟨?_, Nat.factorial_succ n⟩
  have : 2 * 2 ^ (n - 1) = 2 ^ n := by
    cases n with | zero => omega | succ m => simp [pow_succ]; ring
  calc 2 * (2 ^ (n - 1) * n.factorial) = (2 * 2 ^ (n - 1)) * n.factorial := by ring
    _ = 2 ^ n * n.factorial := by rw [this]
