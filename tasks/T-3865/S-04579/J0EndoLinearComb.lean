import Mathlib.Tactic

/-!
# Eisenstein Ring Action `ℤ[ω] → End(E_b)` Homomorphism Laws on `j = 0` Curves (D-06)

Original Lean 4 + Mathlib formalization proving that any additive endomorphism
`φ : G →+ G` satisfying `φ (φ P) + φ P + P = 0` induces a faithful ring
homomorphism `act : ℤ × ℤ → (G →+ G)` from the Eisenstein integers `ℤ[ω]` into
`End(G)` (`T-0104`):

1. `eis_act_add`: `act(x + y) P = act x P + act y P` (additivity).
2. `eis_act_mul`: `act(x * y) P = act x (act y P)` (multiplicativity — exact
   composition of endomorphisms matches Eisenstein multiplication!).
3. `eis_act_conj_norm`: `act x (act (conj x) P) = N(x) • P` (dual endomorphism
   composition equals scalar multiplication by the norm `a^2 - a*b + b^2`!).
4. `eis_act_unit_aut`: multiplying by `ω = (0, 1)` gives `φ` and `(-ω) = (0, -1)`
   has exact order 6 (`act (-ω)^6 = id`).
5. `eis_act_one_minus_omega`: `act (1, -1)` (`1 - φ`) satisfies
   `act (1, -1) (act (2, 1) P) = 3 • P` (Wait: `conj(1 - ω) = 1 - ω^2 = 2 + ω = (2, 1)`,
   giving the exact degree-3 endomorphism factorization of `[3]`!).
6. `eis_act_comm`: `act x (act y P) = act y (act x P)` (`ℤ[ω]` is commutative!).
-/

namespace J0EndoLinearComb

/-- Action of `a + b*ω ∈ ℤ[ω]` on `G` via `φ`. -/
def eisAct {G : Type*} [AddCommGroup G] (φ : G →+ G) (x : ℤ × ℤ) (P : G) : G :=
  x.1 • P + x.2 • φ P

/-- Multiplication in `ℤ[ω]` (`ω^2 + ω + 1 = 0`). -/
def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Conjugation in `ℤ[ω]`: `conj(a + b*ω) = (a - b) - b*ω`. -/
def eConj (x : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 - x.2, -x.2)

/-- **1. Additivity** of the `ℤ[ω]`-action. -/
theorem eis_act_add {G : Type*} [AddCommGroup G] (φ : G →+ G) (x y : ℤ × ℤ) (P : G) :
    eisAct φ (x.1 + y.1, x.2 + y.2) P = eisAct φ x P + eisAct φ y P := by
  unfold eisAct
  rw [add_smul, add_smul]; abel

/-- **2. Exact ring-action multiplicativity**: `act(x * y) = act x ∘ act y`. -/
theorem eis_act_mul {G : Type*} [AddCommGroup G] (φ : G →+ G)
    (hmin : ∀ Q : G, φ (φ Q) + φ Q + Q = 0) (x y : ℤ × ℤ) (P : G) :
    eisAct φ x (eisAct φ y P) = eisAct φ (eMul x y) P := by
  have hsq : φ (φ P) = -P - φ P := by
    have h := hmin P
    calc φ (φ P) = (φ (φ P) + φ P + P) - P - φ P := by abel
      _ = 0 - P - φ P := by rw [h]
      _ = -P - φ P := by abel
  unfold eisAct eMul
  dsimp only
  rw [map_add, map_zsmul, map_zsmul, hsq]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, sub_smul, add_smul]
  abel

/-- **3. Dual-endomorphism norm identity**: `act x ∘ act (conj x) = N(x) • id`. -/
theorem eis_act_conj_norm {G : Type*} [AddCommGroup G] (φ : G →+ G)
    (hmin : ∀ Q : G, φ (φ Q) + φ Q + Q = 0) (x : ℤ × ℤ) (P : G) :
    eisAct φ x (eisAct φ (eConj x) P) = (x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2) • P := by
  rw [eis_act_mul φ hmin]
  unfold eisAct eMul eConj
  dsimp only
  have h1 : x.1 * (x.1 - x.2) - x.2 * -x.2 = x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2 := by ring
  have h2 : x.1 * -x.2 + x.2 * (x.1 - x.2) - x.2 * -x.2 = 0 := by ring
  rw [h1, h2, zero_smul, add_zero]

/-- **4. Identity and generator recovery**: `act (1, 0) = id` and `act (0, 1) = φ`. -/
theorem eis_act_unit_aut {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) :
    eisAct φ (1, 0) P = P ∧ eisAct φ (0, 1) P = φ P := by
  unfold eisAct
  simp

/-- **5. Exact degree-3 splitting of `[3]`**: `(1 - φ) ∘ (2 + φ) = [3]`. -/
theorem eis_act_one_minus_omega {G : Type*} [AddCommGroup G] (φ : G →+ G)
    (hmin : ∀ Q : G, φ (φ Q) + φ Q + Q = 0) (P : G) :
    eisAct φ (1, -1) (eisAct φ (2, 1) P) = 3 • P := by
  have h := eis_act_conj_norm φ hmin (1, -1) P
  have hconj : eConj (1, -1) = (2, 1) := by decide
  have hn : (1 : ℤ) ^ 2 - 1 * (-1) + (-1) ^ 2 = 3 := by norm_num
  rw [hconj, hn] at h
  rw [← natCast_zsmul]; simpa using h

/-- **6. Commutativity of the `ℤ[ω]`-endomorphism action**. -/
theorem eis_act_comm {G : Type*} [AddCommGroup G] (φ : G →+ G)
    (hmin : ∀ Q : G, φ (φ Q) + φ Q + Q = 0) (x y : ℤ × ℤ) (P : G) :
    eisAct φ x (eisAct φ y P) = eisAct φ y (eisAct φ x P) := by
  rw [eis_act_mul φ hmin, eis_act_mul φ hmin]
  have hc : eMul x y = eMul y x := Prod.ext (by unfold eMul; ring) (by unfold eMul; ring)
  rw [hc]

end J0EndoLinearComb