import Mathlib.Tactic

/-!
# T-9902 (Wave R1087 Step 2): Lossless Prime-Subgroup ECDLP Transfer `E^d(F_p) → E(F_{p^2})`

Machine-checks the complete algebraic, scalar-transport, and base-change theory for
transferring a prime-order-subgroup ECDLP instance from the quadratic twist
`E^d : d * y^2 = x^3 + a*x + b` to the base curve `E : y^2 = x^3 + a*x + b` over `F_{p^2}`:

1. **Concrete Full-Case Group-Law Equivariance (`psi_add`, `psi_smul`):**
   For `psi s : Pt L → Pt L` (`inf ↦ inf`, `aff x y ↦ aff x (y * s)`) with `s^2 = d`,
   `d ≠ 0`, `(2 : L) ≠ 0`, proves `psi s (twistAdd a d P Q) = swAdd a (psi s P) (psi s Q)`
   across all addition branches (identity, inverses, doubling, distinct chords) and
   inductive scalar transport `psi s (twistSmul a d n P) = swSmul a n (psi s P)`.
2. **Concrete Lossless DLP Equivalence (`concrete_dlp_transfer_iff`, `concrete_order_transfer_iff`):**
   `Q = twistSmul a d n P ↔ psi s Q = swSmul a n (psi s P)` and exact order preservation
   `twistSmul a d k P = inf ↔ swSmul a k (psi s P) = inf`.
3. **Abstract Prime-Subgroup Order & Modular Uniqueness (`abstract_dlp_transfer_mod_r`):**
   For any injective group homomorphism `f : G →+ H` and prime-order generator `P`
   with `addOrderOf P = r`, proves `addOrderOf (f P) = r`, `Q = n • P ↔ f Q = n • f P`,
   and `(n₁ : ZMod r) = (n₂ : ZMod r)` whenever `Q = n₁ • P` and `f Q = n₂ • f P`.
4. **Exact `F_{p^2}` Base-Change Identity & Order Divisibility:**
   Proves the Weil eigenvalue factorization `(1 - α^2)*(1 - β^2) = (1 - α)*(1 - β)*(1 + α)*(1 + β)`,
   the integer base-change identity `#E(F_{p^2}) = p^2 + 1 - (t^2 - 2*p) = (p + 1 - t)*(p + 1 + t)
   = #E(F_p) * #E^d(F_p)`, and divisibility transfer `r ∣ #E^d(F_p) → r ∣ #E(F_{p^2})`.
-/

namespace ECDLP.R1087.Transfer

-- ============================================================================
-- Section 1: Projective Points, Addition Laws, and Twist Isomorphism
-- ============================================================================

/-- Point on an elliptic curve over `L`: either infinity `inf` or affine `aff x y`. -/
inductive Pt (L : Type*) where
  | inf : Pt L
  | aff : L → L → Pt L
  deriving DecidableEq

/-- Twist isomorphism `ψ : E^d → E`, `inf ↦ inf`, `(x, y) ↦ (x, y * s)` with `s^2 = d`. -/
def psi {L : Type*} [Field L] (s : L) : Pt L → Pt L
  | Pt.inf => Pt.inf
  | Pt.aff x y => Pt.aff x (y * s)

/-- Inverse twist isomorphism `ψ⁻¹ : E → E^d`, `inf ↦ inf`, `(x, y) ↦ (x, y / s)`. -/
def psiInv {L : Type*} [Field L] (s : L) : Pt L → Pt L
  | Pt.inf => Pt.inf
  | Pt.aff x y => Pt.aff x (y / s)

/-- Negation on both `E` and `E^d`: `-(x, y) = (x, -y)`. -/
def ptNeg {L : Type*} [Field L] : Pt L → Pt L
  | Pt.inf => Pt.inf
  | Pt.aff x y => Pt.aff x (-y)

/-- Complete chord-and-tangent addition on short-Weierstrass curve `E : y^2 = x^3 + a*x + b`.
(On-curve points with `x₁ = x₂` satisfy `y₁ = 0 → y₂ = 0 → y₁ + y₂ = 0`, so guarding
`y₁ + y₂ = 0 ∨ y₁ = 0` matches standard chord-and-tangent addition identically.) -/
def swAdd {L : Type*} [Field L] [DecidableEq L] (a : L) : Pt L → Pt L → Pt L
  | Pt.inf, Q => Q
  | P, Pt.inf => P
  | Pt.aff x1 y1, Pt.aff x2 y2 =>
    if x1 = x2 then
      if y1 + y2 = 0 ∨ y1 = 0 then Pt.inf
      else
        let lam := (3 * x1 ^ 2 + a) / (2 * y1)
        let x3 := lam ^ 2 - 2 * x1
        let y3 := lam * (x1 - x3) - y1
        Pt.aff x3 y3
    else
      let lam := (y2 - y1) / (x2 - x1)
      let x3 := lam ^ 2 - x1 - x2
      let y3 := lam * (x1 - x3) - y1
      Pt.aff x3 y3

/-- Complete chord-and-tangent addition on quadratic twist `E^d : d*y^2 = x^3 + a*x + b`. -/
def twistAdd {L : Type*} [Field L] [DecidableEq L] (a d : L) : Pt L → Pt L → Pt L
  | Pt.inf, Q => Q
  | P, Pt.inf => P
  | Pt.aff x1 y1, Pt.aff x2 y2 =>
    if x1 = x2 then
      if y1 + y2 = 0 ∨ y1 = 0 then Pt.inf
      else
        let lam := (3 * x1 ^ 2 + a) / (2 * d * y1)
        let x3 := d * lam ^ 2 - 2 * x1
        let y3 := lam * (x1 - x3) - y1
        Pt.aff x3 y3
    else
      let lam := (y2 - y1) / (x2 - x1)
      let x3 := d * lam ^ 2 - x1 - x2
      let y3 := lam * (x1 - x3) - y1
      Pt.aff x3 y3

/-- Nonnegative scalar multiplication `[n]P` on `E` (strictly unreduced). -/
def swSmul {L : Type*} [Field L] [DecidableEq L] (a : L) : ℕ → Pt L → Pt L
  | 0, _ => Pt.inf
  | n + 1, P => swAdd a (swSmul a n P) P

/-- Nonnegative scalar multiplication `[n]P` on `E^d` (strictly unreduced). -/
def twistSmul {L : Type*} [Field L] [DecidableEq L] (a d : L) : ℕ → Pt L → Pt L
  | 0, _ => Pt.inf
  | n + 1, P => twistAdd a d (twistSmul a d n P) P

theorem s_ne_zero {L : Type*} [Field L] {s d : L} (hs : s ^ 2 = d) (hd : d ≠ 0) : s ≠ 0 := by
  intro h0
  apply hd
  rw [← hs, h0]
  ring

theorem psiInv_psi {L : Type*} [Field L] {s d : L} (hs : s ^ 2 = d) (hd : d ≠ 0) (P : Pt L) :
    psiInv s (psi s P) = P := by
  have hs0 : s ≠ 0 := s_ne_zero hs hd
  cases P with
  | inf => rfl
  | aff x y =>
    simp only [psi, psiInv, mul_div_cancel_right₀ y hs0]

theorem psi_psiInv {L : Type*} [Field L] {s d : L} (hs : s ^ 2 = d) (hd : d ≠ 0) (P : Pt L) :
    psi s (psiInv s P) = P := by
  have hs0 : s ≠ 0 := s_ne_zero hs hd
  cases P with
  | inf => rfl
  | aff x y =>
    simp only [psi, psiInv, div_mul_cancel₀ y hs0]

theorem psi_injective {L : Type*} [Field L] {s d : L} (hs : s ^ 2 = d) (hd : d ≠ 0) :
    Function.Injective (psi s) := by
  intro P Q h
  calc P = psiInv s (psi s P) := (psiInv_psi hs hd P).symm
    _ = psiInv s (psi s Q) := by rw [h]
    _ = Q := psiInv_psi hs hd Q

theorem psi_neg {L : Type*} [Field L] (s : L) (P : Pt L) :
    psi s (ptNeg P) = ptNeg (psi s P) := by
  cases P with
  | inf => rfl
  | aff x y =>
    simp only [psi, ptNeg, neg_mul]

/-- **Theorem 1 (Full-Case Elliptic Addition Equivariance):**
For every `P, Q : Pt L`, `psi s (twistAdd a d P Q) = swAdd a (psi s P) (psi s Q)`. -/
theorem psi_add {L : Type*} [Field L] [DecidableEq L] (a d s : L)
    (h2 : (2 : L) ≠ 0) (hs : s ^ 2 = d) (hd : d ≠ 0) (P Q : Pt L) :
    psi s (twistAdd a d P Q) = swAdd a (psi s P) (psi s Q) := by
  have hs0 : s ≠ 0 := s_ne_zero hs hd
  cases P with
  | inf =>
    cases Q <;> rfl
  | aff x1 y1 =>
    cases Q with
    | inf => rfl
    | aff x2 y2 =>
      simp only [psi, twistAdd, swAdd]
      by_cases hx : x1 = x2
      · simp only [hx, ↓reduceIte]
        have hcond : (y1 * s + y2 * s = 0 ∨ y1 * s = 0) ↔ (y1 + y2 = 0 ∨ y1 = 0) := by
          constructor
          · intro h
            rcases h with hsum | hz
            · left
              have : (y1 + y2) * s = 0 := by linear_combination hsum
              exact (mul_eq_zero.mp this).resolve_right hs0
            · right
              exact (mul_eq_zero.mp hz).resolve_right hs0
          · intro h
            rcases h with hsum | hz
            · left; linear_combination s * hsum
            · right; rw [hz, zero_mul]
        by_cases hc : y1 + y2 = 0 ∨ y1 = 0
        · have hc' : y1 * s + y2 * s = 0 ∨ y1 * s = 0 := hcond.mpr hc
          simp only [hc, hc', ↓reduceIte]
        · have hc' : ¬ (y1 * s + y2 * s = 0 ∨ y1 * s = 0) := fun h => hc (hcond.mp h)
          simp only [hc, hc', ↓reduceIte]
          have hy1 : y1 ≠ 0 := fun h => hc (Or.inr h)
          congr 1
          · rw [← hs]
            field_simp [h2, hs0, hy1]
          · rw [← hs]
            field_simp [h2, hs0, hy1]
      · simp only [hx, ↓reduceIte]
        have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        congr 1
        · rw [← hs]
          field_simp [h21]
        · rw [← hs]
          field_simp [h21]

/-- **Theorem 2 (Exact Concrete Scalar-Multiplication Transport):**
For every `n : ℕ` and `P : Pt L`, `psi s ([n]P on E^d) = [n](psi s P) on E`. -/
theorem psi_smul {L : Type*} [Field L] [DecidableEq L] (a d s : L)
    (h2 : (2 : L) ≠ 0) (hs : s ^ 2 = d) (hd : d ≠ 0) (n : ℕ) (P : Pt L) :
    psi s (twistSmul a d n P) = swSmul a n (psi s P) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [twistSmul, swSmul]
    rw [psi_add a d s h2 hs hd (twistSmul a d k P) P, ih]

/-- **Theorem 3 (Concrete Lossless DLP Equivalence):**
`Q = [n]P` on `E^d` if and only if `psi s Q = [n](psi s P)` on `E`. -/
theorem concrete_dlp_transfer_iff {L : Type*} [Field L] [DecidableEq L] (a d s : L)
    (h2 : (2 : L) ≠ 0) (hs : s ^ 2 = d) (hd : d ≠ 0) (n : ℕ) (P Q : Pt L) :
    Q = twistSmul a d n P ↔ psi s Q = swSmul a n (psi s P) := by
  rw [← psi_smul a d s h2 hs hd n P]
  exact ⟨fun h => congrArg (psi s) h, fun h => psi_injective hs hd h⟩

/-- **Theorem 4 (Exact Concrete Order Preservation):**
`[k]P = O` on `E^d` if and only if `[k](psi s P) = O` on `E`. -/
theorem concrete_order_transfer_iff {L : Type*} [Field L] [DecidableEq L] (a d s : L)
    (h2 : (2 : L) ≠ 0) (hs : s ^ 2 = d) (hd : d ≠ 0) (k : ℕ) (P : Pt L) :
    twistSmul a d k P = Pt.inf ↔ swSmul a k (psi s P) = Pt.inf := by
  rw [← psi_smul a d s h2 hs hd k P]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact psi_injective hs hd (h.trans rfl)

-- ============================================================================
-- Section 2: Abstract Injective Homomorphism Prime-Subgroup DLP Transfer
-- ============================================================================

/-- Exact order preservation under any injective additive group homomorphism `f : G →+ H`. -/
theorem transfer_addOrderOf {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (hf : Function.Injective f) (P : G) :
    addOrderOf (f P) = addOrderOf P :=
  addOrderOf_injective f hf P

/-- Lossless DLP equivalence under any injective additive group homomorphism `f : G →+ H`. -/
theorem transfer_dlp_iff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (hf : Function.Injective f) (n : ℕ) (P Q : G) :
    Q = n • P ↔ f Q = n • f P := by
  rw [← map_nsmul]
  exact ⟨fun h => congrArg f h, fun h => hf h⟩

/-- **Theorem 5 (Lossless Prime-Subgroup DLP Uniqueness mod `r`):**
If `f : G →+ H` is an injective group homomorphism, `addOrderOf P = r`, `Q = n₁ • P` in `G`,
and `f Q = n₂ • f P` in `H`, then `(n₁ : ZMod r) = (n₂ : ZMod r)`. -/
theorem abstract_dlp_transfer_mod_r {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (hf : Function.Injective f) {r n1 n2 : ℕ} {P Q : G}
    (hord : addOrderOf P = r)
    (h1 : Q = n1 • P) (h2 : f Q = n2 • f P) :
    (n1 : ZMod r) = (n2 : ZMod r) := by
  have heq : n1 • P = n2 • P := by
    apply hf
    rw [map_nsmul, map_nsmul, ← h2, h1, map_nsmul]
  have hmod : n1 ≡ n2 [MOD addOrderOf P] := nsmul_eq_nsmul_iff_modEq.mp heq
  rw [hord] at hmod
  exact (ZMod.natCast_eq_natCast_iff n1 n2 r).mpr hmod

-- ============================================================================
-- Section 3: Exact F_{p^2} Base-Change Identity and Order Divisibility
-- ============================================================================

/-- Weil Frobenius-eigenvalue factorization over any `[CommRing R]`:
`(1 - α^2)*(1 - β^2) = ((1 - α)*(1 - β)) * ((1 + α)*(1 + β))`. -/
theorem weil_base_change_factorization {R : Type*} [CommRing R] (α β : R) :
    (1 - α ^ 2) * (1 - β ^ 2) = ((1 - α) * (1 - β)) * ((1 + α) * (1 + β)) := by
  ring

/-- Exact Frobenius trace base-change identity over `ℤ`:
If `#E(F_p) = p + 1 - t`, `#E^d(F_p) = p + 1 + t`, and `#E(F_{p^2}) = p^2 + 1 - (t^2 - 2*p)`,
then `#E(F_{p^2}) = #E(F_p) * #E^d(F_p)`. -/
theorem card_fp2_eq_mul_twist (p t : ℤ) :
    p ^ 2 + 1 - (t ^ 2 - 2 * p) = (p + 1 - t) * (p + 1 + t) := by
  ring

/-- Order-complement consistency: `#E(F_p) + #E^d(F_p) = 2*p + 2`. -/
theorem card_complement_int (p t : ℤ) :
    (p + 1 - t) + (p + 1 + t) = 2 * p + 2 := by
  ring

/-- **Theorem 6 (Order-Divisibility Transfer to `E(F_{p^2})`):**
If `r ∣ #E^d(F_p)` (`r ∣ (p + 1 + t)`), then `r ∣ #E(F_{p^2})` (`r ∣ p^2 + 1 - (t^2 - 2*p)`). -/
theorem order_dvd_fp2_of_dvd_twist {r p t : ℤ} (hr : r ∣ (p + 1 + t)) :
    r ∣ (p ^ 2 + 1 - (t ^ 2 - 2 * p)) := by
  rw [card_fp2_eq_mul_twist]
  exact dvd_mul_of_dvd_right hr (p + 1 - t)

/-- Natural-number version: if `N_E2 = N_E * N_Ed` and `r ∣ N_Ed`, then `r ∣ N_E2`. -/
theorem order_dvd_fp2_nat {r N_E N_Ed N_E2 : ℕ}
    (hprod : N_E2 = N_E * N_Ed) (hr : r ∣ N_Ed) :
    r ∣ N_E2 := by
  rw [hprod]
  exact dvd_mul_of_dvd_right hr N_E

end ECDLP.R1087.Transfer
