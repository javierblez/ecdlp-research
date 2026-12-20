import Mathlib

namespace T2486_R49_1

/-! ## Part 1: Eisenstein `G_6` action on 2D GLV scalar pairs `(k1, k2) : ZMod r × ZMod r` -/

section EisensteinAction

variable {r : ℕ}

/-- Eisenstein endomorphism action `phi(k1, k2) = (-k2, k1 - k2)` on `(ZMod r)^2`. -/
def phiAct (p : ZMod r × ZMod r) : ZMod r × ZMod r :=
  (-p.2, p.1 - p.2)

/-- `phi^2 + phi + 1 = 0` on `(ZMod r)^2`. -/
theorem phiAct_char_poly (p : ZMod r × ZMod r) :
    (phiAct (phiAct p)).1 + (phiAct p).1 + p.1 = 0 ∧
    (phiAct (phiAct p)).2 + (phiAct p).2 + p.2 = 0 := by
  simp only [phiAct]
  constructor <;> ring

/-- `phi^3 = 1` (exact order-3 endomorphism) on `(ZMod r)^2`. -/
theorem phiAct_cube (p : ZMod r × ZMod r) :
    phiAct (phiAct (phiAct p)) = p := by
  rcases p with ⟨k1, k2⟩
  simp only [phiAct, Prod.mk.injEq]
  constructor <;> ring

/-- Order-6 generator `psi(k1, k2) = -phi(k1, k2) = (k2, k2 - k1)` of `G_6 = {±1, ±phi, ±phi^2}`. -/
def psiAct (p : ZMod r × ZMod r) : ZMod r × ZMod r :=
  (p.2, p.2 - p.1)

/-- `psi^3 = -1` on `(ZMod r)^2`. -/
theorem psiAct_cube (p : ZMod r × ZMod r) :
    psiAct (psiAct (psiAct p)) = (-p.1, -p.2) := by
  simp only [psiAct, Prod.mk.injEq]
  constructor <;> ring

/-- `psi^6 = 1` (exact order-6 action of `G_6`) on `(ZMod r)^2`. -/
theorem psiAct_six (p : ZMod r × ZMod r) :
    psiAct^[6] p = p := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [psiAct_cube, psiAct_cube]
  ext <;> simp

/-- Eigenvalue compatibility: when `lam^2 + lam + 1 = 0` in `ZMod r`,
`(phiAct p).1 + (phiAct p).2 * lam = lam * (p.1 + p.2 * lam)`. -/
theorem phiAct_eigen_compat (lam : ZMod r) (hlam : lam ^ 2 + lam + 1 = 0)
    (p : ZMod r × ZMod r) :
    (phiAct p).1 + (phiAct p).2 * lam = lam * (p.1 + p.2 * lam) := by
  simp only [phiAct]
  linear_combination -p.2 * hlam

/-- Explicit bijection `phiActEquiv` of `(ZMod r)^2`. -/
def phiActEquiv : (ZMod r × ZMod r) ≃ (ZMod r × ZMod r) where
  toFun := phiAct
  invFun p := (p.2 - p.1, -p.1)
  left_inv p := by ext <;> simp only [phiAct] <;> ring
  right_inv p := by ext <;> simp only [phiAct] <;> ring

end EisensteinAction

/-! ## Part 2: Signed Non-Adjacent Form (NAF) uniqueness & exact 1D/2D cardinality -/

/-- Valid signed NAF digit predicate: `d ∈ {-1, 0, 1}`. -/
def isNAFDigit (d : ℤ) : Prop := d = -1 ∨ d = 0 ∨ d = 1

/-- Valid signed NAF vector (LSB first): all digits in `{-1, 0, 1}` and no two adjacent nonzeros. -/
def isNAF : List ℤ → Prop
  | [] => True
  | [d] => isNAFDigit d
  | d1 :: d2 :: ds => isNAFDigit d1 ∧ (d1 = 0 ∨ d2 = 0) ∧ isNAF (d2 :: ds)

/-- Integer value of a signed digit list `d_0 + 2 d_1 + 4 d_2 + ...`. -/
def nafVal : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + 2 * nafVal ds

theorem nafVal_even_of_head_zero {ds : List ℤ} (h : ds = [] ∨ ∃ ds', ds = 0 :: ds') :
    2 ∣ nafVal ds := by
  rcases h with rfl | ⟨ds', rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨nafVal ds', by simp [nafVal]⟩

/-- **Signed NAF Uniqueness**: any two valid NAF vectors of equal length with the same
integer value `nafVal` are identical. -/
theorem naf_unique : ∀ (a b : List ℤ), a.length = b.length →
    isNAF a → isNAF b → nafVal a = nafVal b → a = b
  | [], [], _, _, _, _ => rfl
  | [d1], [d2], _, _, _, hval => by
    simp only [nafVal] at hval
    have : d1 = d2 := by omega
    rw [this]
  | d1 :: d2 :: ds1, e1 :: e2 :: ds2, hlen, ha, hb, hval => by
    obtain ⟨hd1, hadj1, htail1⟩ := ha
    obtain ⟨he1, hadj2, htail2⟩ := hb
    simp only [nafVal] at hval
    have hhead : d1 = e1 := by
      rcases hd1 with rfl | rfl | rfl <;> rcases he1 with rfl | rfl | rfl
      · rfl
      · omega
      · have h1 : d2 = 0 := hadj1.resolve_left (by omega)
        have h2 : e2 = 0 := hadj2.resolve_left (by omega)
        subst h1; subst h2; omega
      · omega
      · rfl
      · omega
      · have h1 : d2 = 0 := hadj1.resolve_left (by omega)
        have h2 : e2 = 0 := hadj2.resolve_left (by omega)
        subst h1; subst h2; omega
      · omega
      · rfl
    subst hhead
    have htail_val : nafVal (d2 :: ds1) = nafVal (e2 :: ds2) := by
      simp only [nafVal]
      omega
    have htail_len : (d2 :: ds1).length = (e2 :: ds2).length := by
      simpa using hlen
    have htail_eq := naf_unique (d2 :: ds1) (e2 :: ds2) htail_len htail1 htail2 htail_val
    rw [htail_eq]

/-- Exact 1D NAF cardinality `nafCard L W = 2^W * C(L - W + 1, W)`. -/
def nafCard (L W : ℕ) : ℕ := 2 ^ W * Nat.choose (L - W + 1) W

/-- Exact 2D GLV-NAF cardinality `nafCard L1 W1 * nafCard L2 W2`. -/
def glvNafCard (L1 W1 L2 W2 : ℕ) : ℕ := nafCard L1 W1 * nafCard L2 W2

/-- Exact Pascal-type recurrence for `nafCard`:
a length-`(L+2)` weight-`W` NAF starts with `0` (followed by length `L+1`, weight `W`)
or with `±1, 0` (followed by length `L`, weight `W-1`). -/
theorem nafCard_recurrence (L W : ℕ) (hW : 1 ≤ W) (hWL : W ≤ L + 1) :
    nafCard (L + 2) W = nafCard (L + 1) W + 2 * nafCard L (W - 1) := by
  unfold nafCard
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hW
  have h1 : L + 2 - (k + 1) + 1 = (L + 1 - (k + 1) + 1) + 1 := by omega
  have h2 : L + 1 - (k + 1) + 1 = L - k + 1 := by omega
  rw [h1, Nat.choose_succ_succ, mul_add, h2]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hk : k + 1 - 1 = k := by omega
  rw [hk, hpow]
  ring

/-- Closed-form product expression for `glvNafCard`. -/
theorem glvNafCard_eq (L1 W1 L2 W2 : ℕ) :
    glvNafCard L1 W1 L2 W2 =
      2 ^ (W1 + W2) * (Nat.choose (L1 - W1 + 1) W1 * Nat.choose (L2 - W2 + 1) W2) := by
  unfold glvNafCard nafCard
  rw [pow_add]
  ring

/-! ## Part 3: `G_6`-orbit finite-`r` GGM upper bound over the 2D GLV-NAF class -/

/-- **G_6-orbit finite-`r` GGM upper bound**: if a winning subset `W_set ⊆ S` of a
2D GLV-NAF search space `S` of cardinality `glvNafCard L1 W1 L2 W2 > 0` has
`|W_set| ≤ 6 * C(t + 2, 2) + 1` (at most `6` orbit-equivalent collisions per query pair
plus `1` final guess), then `|W_set| / |S| ≤ (6 * C(t + 2, 2) + 1) / glvNafCard`. -/
theorem glv_naf_ggm_bound {α : Type*} [Fintype α] [DecidableEq α]
    (S W_set : Finset α) (L1 W1 L2 W2 t : ℕ)
    (hS : S.card = glvNafCard L1 W1 L2 W2)
    (hpos : 0 < glvNafCard L1 W1 L2 W2)
    (hwin : W_set.card ≤ 6 * Nat.choose (t + 2) 2 + 1) :
    (W_set.card : ℚ) / (S.card : ℚ) ≤
      ((6 * Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) / (glvNafCard L1 W1 L2 W2 : ℚ) := by
  rw [hS]
  have hposQ : (0 : ℚ) < (glvNafCard L1 W1 L2 W2 : ℚ) := Nat.cast_pos.mpr hpos
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hwin) (le_of_lt hposQ)

end T2486_R49_1
