import Mathlib

namespace GoldreichLevinECDLP
open Finset BigOperators

abbrev Vec2 (n : ℕ) := Fin n → ZMod 2
abbrev Basis (k n : ℕ) := Fin k → Vec2 n

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  rcases zmod2_cases a with rfl | rfl
  · exact absurd rfl h
  · rfl

lemma vec2_add_self {n : ℕ} (x : Vec2 n) : x + x = 0 := by
  funext i; exact zmod2_add_self (x i)

lemma vec2_add_eq_zero_iff {n : ℕ} (x y : Vec2 n) : x + y = 0 ↔ x = y := by
  constructor
  · intro h; funext i; exact (zmod2_add_eq_zero_iff (x i) (y i)).mp (congr_fun h i)
  · rintro rfl; exact vec2_add_self x

lemma vec2_add_eq_iff {n : ℕ} (x y z : Vec2 n) : x + y = z ↔ x = z + y := by
  constructor
  · intro h; funext i; have hi : x i + y i = z i := congr_fun h i
    rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy <;>
    rcases zmod2_cases (z i) with hz | hz <;> simp_all <;> decide
  · intro h; funext i; have hi : x i = z i + y i := congr_fun h i
    rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy <;>
    rcases zmod2_cases (z i) with hz | hz <;> simp_all <;> decide

lemma card_vec2 (n : ℕ) : Fintype.card (Vec2 n) = 2 ^ n := by
  simp [Vec2, Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma card_vec2_rat (n : ℕ) : (Fintype.card (Vec2 n) : ℚ) = (2 : ℚ) ^ n := by
  rw [card_vec2]; push_cast; rfl

def dot2 {n : ℕ} (x s : Vec2 n) : ZMod 2 := ∑ i : Fin n, x i * s i

lemma dot2_comm {n : ℕ} (x s : Vec2 n) : dot2 x s = dot2 s x :=
  sum_congr rfl (fun i _ => mul_comm (x i) (s i))

lemma dot2_zero_left {n : ℕ} (s : Vec2 n) : dot2 0 s = 0 := by simp [dot2]
lemma dot2_zero_right {n : ℕ} (x : Vec2 n) : dot2 x 0 = 0 := by simp [dot2]

lemma dot2_add_left {n : ℕ} (x y s : Vec2 n) : dot2 (x + y) s = dot2 x s + dot2 y s := by
  simp only [dot2, Pi.add_apply, add_mul, sum_add_distrib]

lemma dot2_add_right {n : ℕ} (x s t : Vec2 n) : dot2 x (s + t) = dot2 x s + dot2 x t := by
  simp only [dot2, Pi.add_apply, mul_add, sum_add_distrib]

def basisVec {n : ℕ} (i : Fin n) : Vec2 n := fun j => if j = i then 1 else 0

lemma dot2_basisVec_right {n : ℕ} (x : Vec2 n) (i : Fin n) : dot2 x (basisVec i) = x i := by
  simp only [dot2, basisVec]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (mem_univ i) hi

lemma dot2_basisVec_left {n : ℕ} (i : Fin n) (s : Vec2 n) : dot2 (basisVec i) s = s i := by
  rw [dot2_comm, dot2_basisVec_right]

def signBit (b : ZMod 2) : ℚ := if b = 0 then 1 else -1

lemma signBit_zero : signBit 0 = 1 := by simp [signBit]

lemma signBit_one : signBit 1 = -1 := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [signBit, h]

lemma signBit_add (a b : ZMod 2) : signBit (a + b) = signBit a * signBit b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [signBit_zero]
  · simp [signBit_zero, signBit_one]
  · simp [signBit_zero, signBit_one]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, signBit_zero, signBit_one]; norm_num

lemma signBit_sq (a : ZMod 2) : signBit a ^ 2 = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [signBit_zero, signBit_one]

lemma indicator_eq_signBit (a b : ZMod 2) :
    (if a = b then (1 : ℚ) else 0) = (1 + signBit a * signBit b) / 2 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [signBit_zero]
  · simp [h01, signBit_zero, signBit_one]
  · simp [h10, signBit_zero, signBit_one]
  · simp [signBit_one]

def chi {n : ℕ} (x s : Vec2 n) : ℚ := signBit (dot2 x s)

lemma chi_comm {n : ℕ} (x s : Vec2 n) : chi x s = chi s x := by simp only [chi, dot2_comm]
lemma chi_zero_left {n : ℕ} (s : Vec2 n) : chi 0 s = 1 := by simp [chi, dot2_zero_left, signBit_zero]
lemma chi_zero_right {n : ℕ} (x : Vec2 n) : chi x 0 = 1 := by simp [chi, dot2_zero_right, signBit_zero]
lemma chi_add_left {n : ℕ} (x y s : Vec2 n) : chi (x + y) s = chi x s * chi y s := by
  simp only [chi, dot2_add_left, signBit_add]
lemma chi_add_right {n : ℕ} (x s t : Vec2 n) : chi x (s + t) = chi x s * chi x t := by
  simp only [chi, dot2_add_right, signBit_add]
lemma chi_sq {n : ℕ} (x s : Vec2 n) : chi x s ^ 2 = 1 := signBit_sq _

theorem chi_sum_eq {n : ℕ} (x : Vec2 n) :
    ∑ s : Vec2 n, chi x s = if x = 0 then (2 : ℚ) ^ n else 0 := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero_left, card_vec2_rat]
  · simp only [hx, ite_false]
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra h; push_neg at h; exact hx (funext h)
    rcases hex with ⟨i, hi⟩
    have hxi : x i = 1 := zmod2_eq_one_of_ne_zero hi
    have hshift : ∑ s : Vec2 n, chi x (s + basisVec i) = ∑ s : Vec2 n, chi x s :=
      Equiv.sum_comp (Equiv.addRight (basisVec i)) (fun s => chi x s)
    have hneg : ∑ s : Vec2 n, chi x (s + basisVec i) = -(∑ s : Vec2 n, chi x s) := by
      calc ∑ s : Vec2 n, chi x (s + basisVec i)
          = ∑ s : Vec2 n, chi x s * chi x (basisVec i) :=
              sum_congr rfl (fun s _ => chi_add_right x s (basisVec i))
        _ = ∑ s : Vec2 n, chi x s * (-1) := sum_congr rfl (fun s _ => by
              simp [chi, dot2_basisVec_right, hxi, signBit_one])
        _ = (∑ s : Vec2 n, chi x s) * (-1) := (sum_mul _ _ _).symm
        _ = -(∑ s : Vec2 n, chi x s) := by ring
    linarith

theorem chi_ortho {n : ℕ} (x y : Vec2 n) :
    ∑ s : Vec2 n, chi x s * chi y s = if x = y then (2 : ℚ) ^ n else 0 := by
  calc ∑ s : Vec2 n, chi x s * chi y s
      = ∑ s : Vec2 n, chi (x + y) s := sum_congr rfl (fun s _ => (chi_add_left x y s).symm)
    _ = if x + y = 0 then (2 : ℚ) ^ n else 0 := chi_sum_eq (x + y)
    _ = if x = y then (2 : ℚ) ^ n else 0 := by simp only [vec2_add_eq_zero_iff]

theorem chi_ortho_left {n : ℕ} (s t : Vec2 n) :
    ∑ x : Vec2 n, chi x s * chi x t = if s = t then (2 : ℚ) ^ n else 0 := by
  calc ∑ x : Vec2 n, chi x s * chi x t
      = ∑ x : Vec2 n, chi s x * chi t x :=
          sum_congr rfl (fun x _ => by rw [chi_comm x s, chi_comm x t])
    _ = if s = t then (2 : ℚ) ^ n else 0 := chi_ortho s t

def fHat {n : ℕ} (f : Vec2 n → ℚ) (x : Vec2 n) : ℚ :=
  (∑ s : Vec2 n, f s * chi x s) / (2 : ℚ) ^ n

theorem walsh_inversion {n : ℕ} (f : Vec2 n → ℚ) (s : Vec2 n) :
    ∑ x : Vec2 n, fHat f x * chi x s = f s := by
  have h2 : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  calc ∑ x : Vec2 n, fHat f x * chi x s
      = (∑ x : Vec2 n, ∑ t : Vec2 n, f t * (chi x t * chi x s)) / (2 : ℚ) ^ n := by
          rw [sum_div]
          refine sum_congr rfl (fun x _ => ?_)
          simp only [fHat, div_mul_eq_mul_div, sum_mul]
          congr 1; exact sum_congr rfl (fun t _ => by ring)
    _ = (∑ t : Vec2 n, f t * ∑ x : Vec2 n, chi x t * chi x s) / (2 : ℚ) ^ n := by
          rw [sum_comm]; congr 1; exact sum_congr rfl (fun t _ => (mul_sum _ _ _).symm)
    _ = (∑ t : Vec2 n, f t * (if t = s then (2 : ℚ) ^ n else 0)) / (2 : ℚ) ^ n := by
          congr 1; exact sum_congr rfl (fun t _ => by rw [chi_ortho_left])
    _ = (f s * (2 : ℚ) ^ n) / (2 : ℚ) ^ n := by
          congr 1
          rw [sum_eq_single s]
          · simp
          · intro t _ hts; simp [hts]
          · intro hs; exact absurd (mem_univ s) hs
    _ = f s := mul_div_cancel_right₀ (f s) h2

theorem parseval {n : ℕ} (f : Vec2 n → ℚ) :
    ∑ x : Vec2 n, (fHat f x) ^ 2 = (∑ s : Vec2 n, (f s) ^ 2) / (2 : ℚ) ^ n := by
  have h2 : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hnum :
      ∑ x : Vec2 n, (∑ s : Vec2 n, f s * chi x s) ^ 2 =
        (2 : ℚ) ^ n * ∑ s : Vec2 n, (f s) ^ 2 := by
    calc ∑ x : Vec2 n, (∑ s : Vec2 n, f s * chi x s) ^ 2
        = ∑ x : Vec2 n, ∑ s : Vec2 n, ∑ t : Vec2 n, f s * f t * (chi x s * chi x t) := by
            refine sum_congr rfl (fun x _ => ?_)
            rw [sq, sum_mul]
            refine sum_congr rfl (fun s _ => ?_)
            rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)
      _ = ∑ s : Vec2 n, ∑ t : Vec2 n, f s * f t * ∑ x : Vec2 n, chi x s * chi x t := by
            rw [sum_comm]
            refine sum_congr rfl (fun s _ => ?_)
            rw [sum_comm]; exact sum_congr rfl (fun t _ => (mul_sum _ _ _).symm)
      _ = ∑ s : Vec2 n, ∑ t : Vec2 n, f s * f t * (if s = t then (2 : ℚ) ^ n else 0) :=
            sum_congr rfl (fun s _ => sum_congr rfl (fun t _ => by rw [chi_ortho_left]))
      _ = ∑ s : Vec2 n, (2 : ℚ) ^ n * (f s) ^ 2 := by
            refine sum_congr rfl (fun s _ => ?_)
            rw [sum_eq_single s]
            · simp; ring
            · intro t _ hts; simp [Ne.symm hts]
            · intro hs; exact absurd (mem_univ s) hs
      _ = (2 : ℚ) ^ n * ∑ s : Vec2 n, (f s) ^ 2 := (mul_sum _ _ _).symm
  calc ∑ x : Vec2 n, (fHat f x) ^ 2
      = (∑ x : Vec2 n, (∑ s : Vec2 n, f s * chi x s) ^ 2) / ((2 : ℚ) ^ n) ^ 2 := by
          rw [sum_div]; exact sum_congr rfl (fun x _ => div_pow _ _ 2)
    _ = ((2 : ℚ) ^ n * ∑ s : Vec2 n, (f s) ^ 2) / ((2 : ℚ) ^ n) ^ 2 := by rw [hnum]
    _ = (∑ s : Vec2 n, (f s) ^ 2) / (2 : ℚ) ^ n := by field_simp [h2]

theorem parseval_bool {n : ℕ} (P : Vec2 n → ZMod 2) :
    ∑ x : Vec2 n, (fHat (signBit ∘ P) x) ^ 2 = 1 := by
  have h2 : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [parseval]
  have hsum : ∑ s : Vec2 n, ((signBit ∘ P) s) ^ 2 = (2 : ℚ) ^ n := by
    calc ∑ s : Vec2 n, ((signBit ∘ P) s) ^ 2
        = ∑ _s : Vec2 n, (1 : ℚ) := sum_congr rfl (fun s _ => signBit_sq (P s))
      _ = (2 : ℚ) ^ n := by simp [card_vec2_rat]
  rw [hsum, div_self h2]

/-! ## Section 2: Goldreich-Levin Advantage, Heavy-List Bound, and Bent Sharpness -/

def predProb {n : ℕ} (P : Vec2 n → ZMod 2) (x : Vec2 n) : ℚ :=
  ((univ.filter (fun s : Vec2 n => P s = dot2 x s)).card : ℚ) / (2 : ℚ) ^ n

def predAdv {n : ℕ} (P : Vec2 n → ZMod 2) (x : Vec2 n) : ℚ :=
  predProb P x - 1 / 2

theorem predAdv_eq_fHat_div_two {n : ℕ} (P : Vec2 n → ZMod 2) (x : Vec2 n) :
    predAdv P x = fHat (signBit ∘ P) x / 2 := by
  have h2 : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hcard :
      ((univ.filter (fun s : Vec2 n => P s = dot2 x s)).card : ℚ) =
        ∑ s : Vec2 n, (if P s = dot2 x s then (1 : ℚ) else 0) := by
    simp [sum_boole]
  have hsum :
      ∑ s : Vec2 n, (if P s = dot2 x s then (1 : ℚ) else 0) =
        ((2 : ℚ) ^ n + ∑ s : Vec2 n, (signBit ∘ P) s * chi x s) / 2 := by
    calc ∑ s : Vec2 n, (if P s = dot2 x s then (1 : ℚ) else 0)
        = ∑ s : Vec2 n, (1 + signBit (P s) * signBit (dot2 x s)) / 2 :=
            sum_congr rfl (fun s _ => indicator_eq_signBit (P s) (dot2 x s))
      _ = (∑ s : Vec2 n, ((1 : ℚ) + (signBit ∘ P) s * chi x s)) / 2 := by
            rw [← sum_div]; rfl
      _ = ((2 : ℚ) ^ n + ∑ s : Vec2 n, (signBit ∘ P) s * chi x s) / 2 := by
            rw [sum_add_distrib]; simp [card_vec2_rat]
  simp only [predAdv, predProb, fHat]; rw [hcard, hsum]; field_simp [h2]; ring

lemma predAdv_complement {n : ℕ} (P : Vec2 n → ZMod 2) (x : Vec2 n) :
    predAdv (fun s => 1 + P s) x = -predAdv P x := by
  rw [predAdv_eq_fHat_div_two, predAdv_eq_fHat_div_two]
  simp only [fHat, Function.comp_apply, signBit_add, signBit_one]
  have hsum : ∑ s : Vec2 n, (-1) * signBit (P s) * chi x s =
      -(∑ s : Vec2 n, signBit (P s) * chi x s) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl (fun s _ => by ring)
  rw [hsum]; ring

theorem sum_predAdv_sq {n : ℕ} (P : Vec2 n → ZMod 2) :
    ∑ x : Vec2 n, (predAdv P x) ^ 2 = 1 / 4 := by
  calc ∑ x : Vec2 n, (predAdv P x) ^ 2
      = ∑ x : Vec2 n, (fHat (signBit ∘ P) x / 2) ^ 2 :=
          sum_congr rfl (fun x _ => by rw [predAdv_eq_fHat_div_two])
    _ = (∑ x : Vec2 n, (fHat (signBit ∘ P) x) ^ 2) / 4 := by
          rw [sum_div]; exact sum_congr rfl (fun x _ => by ring)
    _ = 1 / 4 := by rw [parseval_bool]

def heavyList {n : ℕ} (P : Vec2 n → ZMod 2) (ε : ℚ) : Finset (Vec2 n) :=
  univ.filter (fun x : Vec2 n => ε ≤ |predAdv P x|)

theorem gl_heavy_list_bound {n : ℕ} (P : Vec2 n → ZMod 2) {ε : ℚ} (hε : 0 < ε) :
    ((heavyList P ε).card : ℚ) ≤ 1 / (4 * ε ^ 2) := by
  have hle : ((heavyList P ε).card : ℚ) * ε ^ 2 ≤ 1 / 4 := by
    calc ((heavyList P ε).card : ℚ) * ε ^ 2
        = ∑ _x ∈ heavyList P ε, ε ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ heavyList P ε, (predAdv P x) ^ 2 := by
            refine sum_le_sum (fun x hx => ?_)
            have hmem : ε ≤ |predAdv P x| := (mem_filter.mp hx).2
            have hsq : ε ^ 2 ≤ |predAdv P x| ^ 2 := by nlinarith
            rwa [sq_abs] at hsq
      _ ≤ ∑ x : Vec2 n, (predAdv P x) ^ 2 := sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ = 1 / 4 := sum_predAdv_sq P
  rw [le_div_iff₀ (by positivity : (0 : ℚ) < 4 * ε ^ 2)]
  linarith

/-- Explicit 2-bit bent function `P(s) = s_0 * s_1`. -/
def bent2 (s : Vec2 2) : ZMod 2 := s 0 * s 1

def vec2TwoEquiv : Vec2 2 ≃ ZMod 2 × ZMod 2 where
  toFun s := (s 0, s 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv s := by funext i; fin_cases i <;> simp
  right_inv p := by rcases p with ⟨a, b⟩; simp

lemma fHat_bent2_exact (x : Vec2 2) :
    fHat (signBit ∘ bent2) x =
      (1 + signBit (x 1) + signBit (x 0) - signBit (x 0) * signBit (x 1)) / 4 := by
  have hsum :
      ∑ s : Vec2 2, (signBit ∘ bent2) s * chi x s =
        1 + signBit (x 1) + signBit (x 0) - signBit (x 0) * signBit (x 1) := by
    rw [← Equiv.sum_comp vec2TwoEquiv.symm, Fintype.sum_prod_type]
    have hZ2 : (univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h2 : ∀ g : ZMod 2 → ℚ, ∑ a : ZMod 2, g a = g 0 + g 1 := by
      intro g; rw [hZ2, sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp_rw [h2]
    have hdot : ∀ a b : ZMod 2, dot2 x (vec2TwoEquiv.symm (a, b)) = x 0 * a + x 1 * b := by
      intro a b; simp [dot2, Fin.sum_univ_two, vec2TwoEquiv]
    simp only [Function.comp_apply, bent2, chi]
    rw [hdot 0 0, hdot 0 1, hdot 1 0, hdot 1 1]
    simp only [vec2TwoEquiv, Equiv.coe_fn_symm_mk, Fin.isValue, ite_true,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false,
      mul_zero, zero_mul, mul_one, zero_add, add_zero, signBit_zero, signBit_one, signBit_add]
    ring
  simp only [fHat]; rw [hsum]; norm_num

theorem bent2_fHat_abs (x : Vec2 2) : |fHat (signBit ∘ bent2) x| = 1 / 2 := by
  rw [fHat_bent2_exact]
  rcases zmod2_cases (x 0) with hx0 | hx0 <;> rcases zmod2_cases (x 1) with hx1 | hx1 <;>
    simp [hx0, hx1, signBit_zero, signBit_one] <;> norm_num

theorem bent2_predAdv_abs (x : Vec2 2) : |predAdv bent2 x| = 1 / 4 := by
  rw [predAdv_eq_fHat_div_two, abs_div, bent2_fHat_abs]; norm_num

theorem bent2_heavyList_card : (heavyList bent2 (1 / 4)).card = 4 := by
  have hall : heavyList bent2 (1 / 4) = univ := by ext x; simp [heavyList, bent2_predAdv_abs]
  rw [hall, card_univ, card_vec2]; norm_num

theorem bent2_gl_sharpness :
    ((heavyList bent2 (1 / 4)).card : ℚ) = 1 / (4 * (1 / 4 : ℚ) ^ 2) := by
  rw [bent2_heavyList_card]; norm_num

def vec2AddEquiv (m₁ m₂ : ℕ) : Vec2 (m₁ + m₂) ≃ Vec2 m₁ × Vec2 m₂ where
  toFun v := (fun i => v (Fin.castAdd m₂ i), fun j => v (Fin.natAdd m₁ j))
  invFun p k := if h : k.1 < m₁ then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - m₁, by omega⟩
  left_inv v := by
    funext k
    by_cases h : k.1 < m₁
    · simp [h, Fin.castAdd]
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; simp [Fin.natAdd]; omega
  right_inv p := by
    rcases p with ⟨u, w⟩; ext i
    · simp [Fin.castAdd, i.isLt]
    · have h : ¬ (m₁ + i.1 < m₁) := by omega
      simp [Fin.natAdd, h]

lemma dot2_vec2AddEquiv (m₁ m₂ : ℕ) (x s : Vec2 (m₁ + m₂)) :
    dot2 x s =
      dot2 (vec2AddEquiv m₁ m₂ x).1 (vec2AddEquiv m₁ m₂ s).1 +
      dot2 (vec2AddEquiv m₁ m₂ x).2 (vec2AddEquiv m₁ m₂ s).2 := by
  simp only [dot2, vec2AddEquiv, Equiv.coe_fn_mk]
  exact Fin.sum_univ_add (fun k => x k * s k)

theorem fHat_prod_split {m₁ m₂ : ℕ} (f₁ : Vec2 m₁ → ℚ) (f₂ : Vec2 m₂ → ℚ)
    (x : Vec2 (m₁ + m₂)) :
    fHat (fun s => f₁ (vec2AddEquiv m₁ m₂ s).1 * f₂ (vec2AddEquiv m₁ m₂ s).2) x =
      fHat f₁ (vec2AddEquiv m₁ m₂ x).1 * fHat f₂ (vec2AddEquiv m₁ m₂ x).2 := by
  set x₁ := (vec2AddEquiv m₁ m₂ x).1
  set x₂ := (vec2AddEquiv m₁ m₂ x).2
  have hsum :
      ∑ s : Vec2 (m₁ + m₂),
          (f₁ (vec2AddEquiv m₁ m₂ s).1 * f₂ (vec2AddEquiv m₁ m₂ s).2) * chi x s =
        (∑ s₁ : Vec2 m₁, f₁ s₁ * chi x₁ s₁) * (∑ s₂ : Vec2 m₂, f₂ s₂ * chi x₂ s₂) := by
    have heq :
        ∑ s : Vec2 (m₁ + m₂),
            (f₁ (vec2AddEquiv m₁ m₂ s).1 * f₂ (vec2AddEquiv m₁ m₂ s).2) * chi x s =
          ∑ p : Vec2 m₁ × Vec2 m₂, (f₁ p.1 * chi x₁ p.1) * (f₂ p.2 * chi x₂ p.2) := by
      rw [← Equiv.sum_comp (vec2AddEquiv m₁ m₂)]
      refine sum_congr rfl (fun s _ => ?_)
      have hchi : chi x s = chi x₁ (vec2AddEquiv m₁ m₂ s).1 * chi x₂ (vec2AddEquiv m₁ m₂ s).2 := by
        simp only [chi, x₁, x₂, dot2_vec2AddEquiv, signBit_add]
      rw [hchi]; ring
    rw [heq, Fintype.sum_prod_type]
    simp_rw [← mul_sum, ← sum_mul]
  simp only [fHat]; rw [hsum, pow_add]; ring

/-- General `2m`-bit inner-product bent function attaining exact Goldreich-Levin equality. -/
def bentIP : (m : ℕ) → Vec2 (2 * m) → ZMod 2
  | 0, _ => 0
  | m + 1, s => bentIP m (vec2AddEquiv (2 * m) 2 s).1 + bent2 (vec2AddEquiv (2 * m) 2 s).2

theorem bentIP_fHat_abs : ∀ (m : ℕ) (x : Vec2 (2 * m)),
    |fHat (signBit ∘ bentIP m) x| = 1 / (2 : ℚ) ^ m
  | 0, x => by
      have h0 : ∑ s : Vec2 0, (signBit ∘ bentIP 0) s * chi x s = 1 := by
        have hcard : Fintype.card (Vec2 0) = 1 := by rw [card_vec2]; simp
        have huniq : ∀ s : Vec2 0, s = 0 := fun s => funext (fun i => Fin.elim0 i)
        calc ∑ s : Vec2 0, (signBit ∘ bentIP 0) s * chi x s
            = ∑ _s : Vec2 0, (1 : ℚ) := sum_congr rfl (fun s _ => by
                rw [huniq s]; change signBit (bentIP 0 0) * chi x 0 = 1
                simp [bentIP, signBit_zero, chi_zero_right])
          _ = 1 := by rw [sum_const, card_univ, hcard]; simp
      rw [fHat, h0]; norm_num
  | m + 1, x => by
      have hcomp : (signBit ∘ bentIP (m + 1)) =
          fun s : Vec2 (2 * m + 2) =>
            (signBit ∘ bentIP m) (vec2AddEquiv (2 * m) 2 s).1 *
            (signBit ∘ bent2) (vec2AddEquiv (2 * m) 2 s).2 := by
        funext s; simp only [Function.comp_apply, bentIP, signBit_add]
      change |fHat (signBit ∘ bentIP (m + 1)) x| = 1 / (2 : ℚ) ^ (m + 1)
      rw [hcomp, fHat_prod_split, abs_mul, bentIP_fHat_abs m, bent2_fHat_abs, pow_succ]; ring

theorem bentIP_predAdv_abs (m : ℕ) (x : Vec2 (2 * m)) :
    |predAdv (bentIP m) x| = 1 / (2 : ℚ) ^ (m + 1) := by
  rw [predAdv_eq_fHat_div_two, abs_div, bentIP_fHat_abs]; norm_num [pow_succ]; ring

theorem bentIP_gl_sharpness (m : ℕ) :
    ((heavyList (bentIP m) (1 / (2 : ℚ) ^ (m + 1))).card : ℚ) =
      1 / (4 * (1 / (2 : ℚ) ^ (m + 1)) ^ 2) := by
  have hall : heavyList (bentIP m) (1 / (2 : ℚ) ^ (m + 1)) = univ := by
    ext x; simp [heavyList, bentIP_predAdv_abs]
  rw [hall, card_univ, card_vec2_rat]
  have h2 : ((2 : ℚ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
  have h2p : (2 : ℚ) ^ (2 * m) = ((2 : ℚ) ^ m) ^ 2 := by rw [mul_comm, pow_mul]
  rw [h2p, pow_succ]; field_simp [h2]; ring

/-! ## Section 3: Pairwise Independence of Subset-XOR Queries & Chebyshev Decoding -/

def xorQuery {k n : ℕ} (R : Basis k n) (a : Vec2 k) : Vec2 n :=
  fun j => ∑ i : Fin k, a i * R i j

lemma dot2_xorQuery {k n : ℕ} (x : Vec2 n) (R : Basis k n) (a : Vec2 k) :
    dot2 x (xorQuery R a) = ∑ i : Fin k, a i * dot2 x (R i) := by
  simp only [dot2, xorQuery]
  calc ∑ j : Fin n, x j * ∑ i : Fin k, a i * R i j
      = ∑ j : Fin n, ∑ i : Fin k, a i * (x j * R i j) := sum_congr rfl (fun j _ => by
          rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring))
    _ = ∑ i : Fin k, ∑ j : Fin n, a i * (x j * R i j) := sum_comm
    _ = ∑ i : Fin k, a i * ∑ j : Fin n, x j * R i j := sum_congr rfl (fun i _ => (mul_sum _ _ _).symm)

theorem xorQuery_single_fiber_card {k n : ℕ} (a : Vec2 k) (ha : a ≠ 0) (u : Vec2 n) :
    (univ.filter (fun R : Basis k n => xorQuery R a = u)).card = (2 ^ n) ^ (k - 1) := by
  have hex : ∃ i₀ : Fin k, a i₀ = 1 := by
    by_contra h; push_neg at h; apply ha; funext i
    rcases zmod2_cases (a i) with hi | hi
    · exact hi
    · exact absurd hi (h i)
  rcases hex with ⟨i₀, hi₀⟩
  let Rest := {i : Fin k // i ≠ i₀}
  let RestF : Finset (Fin k) := univ.erase i₀
  have hsumR : ∀ g : Fin k → ZMod 2, ∑ r : Rest, g r.1 = ∑ i ∈ RestF, g i := by
    intro g; exact (sum_subtype RestF (fun i => by simp [RestF]) g).symm
  let fill (f : Rest → Vec2 n) : Vec2 n := fun j => u j + ∑ r : Rest, a r.1 * f r j
  let build (f : Rest → Vec2 n) : Basis k n := fun i => if h : i = i₀ then fill f else f ⟨i, h⟩
  let e : {R : Basis k n // xorQuery R a = u} ≃ (Rest → Vec2 n) :=
    { toFun := fun R r => R.1 r.1
      invFun := fun f => ⟨build f, by
        funext j; simp only [xorQuery]
        rw [← add_sum_erase _ _ (mem_univ i₀)]
        have h1 : build f i₀ = fill f := by simp [build]
        have hrest : ∑ i ∈ RestF, a i * build f i j = ∑ r : Rest, a r.1 * f r j := by
          rw [← hsumR (fun i => a i * build f i j)]
          exact sum_congr rfl (fun r _ => by simp [build, r.2])
        change a i₀ * build f i₀ j + ∑ i ∈ RestF, a i * build f i j = u j
        rw [h1, hrest, hi₀, one_mul]; simp only [fill]
        rw [add_assoc, zmod2_add_self, add_zero]⟩
      left_inv := fun ⟨R, hR⟩ => by
        apply Subtype.ext; funext i
        by_cases h : i = i₀
        · rw [h]; simp only [build, ↓reduceDIte]; funext j
          have hj : ∑ m : Fin k, a m * R m j = u j := congr_fun hR j
          rw [← add_sum_erase _ _ (mem_univ i₀), hi₀, one_mul] at hj
          change u j + ∑ r : Rest, a r.1 * R r.1 j = R i₀ j
          rw [hsumR (fun m => a m * R m j)]
          change u j + ∑ m ∈ univ.erase i₀, a m * R m j = R i₀ j
          rw [← hj, add_assoc, zmod2_add_self, add_zero]
        · simp [build, h]
      right_inv := fun f => by funext ⟨i, hi⟩; simp [build, hi] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, card_vec2]
  have hcard : Fintype.card Rest = k - 1 := by
    rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
  rw [hcard]

private lemma xorQuery_pair_fiber_triang {k n : ℕ}
    (a b : Vec2 k) (i₁ i₂ : Fin k)
    (ha1 : a i₁ = 1) (hb1 : b i₁ = 0) (hb2 : b i₂ = 1) (u v : Vec2 n) :
    (univ.filter (fun R : Basis k n => xorQuery R a = u ∧ xorQuery R b = v)).card =
      (2 ^ n) ^ (k - 2) := by
  have hne12 : i₁ ≠ i₂ := by intro h; subst h; rw [hb1] at hb2; exact absurd hb2 (by decide)
  let Rest := {i : Fin k // i ≠ i₁ ∧ i ≠ i₂}
  let RestF : Finset (Fin k) := (univ.erase i₁).erase i₂
  have hsumR : ∀ g : Fin k → ZMod 2, ∑ r : Rest, g r.1 = ∑ i ∈ RestF, g i := by
    intro g; exact (sum_subtype RestF (fun i => by simp [RestF, and_comm]) g).symm
  let fill2 (f : Rest → Vec2 n) : Vec2 n := fun j => v j + ∑ r : Rest, b r.1 * f r j
  let fill1 (f : Rest → Vec2 n) : Vec2 n := fun j => u j + a i₂ * fill2 f j + ∑ r : Rest, a r.1 * f r j
  let build (f : Rest → Vec2 n) : Basis k n :=
    fun i => if h1 : i = i₁ then fill1 f else if h2 : i = i₂ then fill2 f else f ⟨i, h1, h2⟩
  have hsplit : ∀ (R : Basis k n) (c : Vec2 k) (j : Fin n),
      ∑ i : Fin k, c i * R i j = c i₁ * R i₁ j + c i₂ * R i₂ j + ∑ i ∈ RestF, c i * R i j := by
    intro R c j
    rw [← add_sum_erase _ _ (mem_univ i₁)]
    have hi2 : i₂ ∈ univ.erase i₁ := mem_erase.mpr ⟨hne12.symm, mem_univ i₂⟩
    rw [← add_sum_erase _ _ hi2, add_assoc]
  let e : {R : Basis k n // xorQuery R a = u ∧ xorQuery R b = v} ≃ (Rest → Vec2 n) :=
    { toFun := fun R r => R.1 r.1
      invFun := fun f => ⟨build f, by
        have hRestEq : ∀ (c : Vec2 k) (j : Fin n),
            ∑ i ∈ RestF, c i * build f i j = ∑ r : Rest, c r.1 * f r j := by
          intro c j; rw [← hsumR (fun i => c i * build f i j)]
          exact sum_congr rfl (fun r _ => by simp [build, r.2.1, r.2.2])
        have h1 : build f i₁ = fill1 f := by simp [build]
        have h2 : build f i₂ = fill2 f := by simp [build, hne12.symm]
        constructor
        · funext j; simp only [xorQuery]
          rw [hsplit (build f) a j, h1, h2, hRestEq a j, ha1, one_mul]; simp only [fill1]
          have hz1 := zmod2_add_self (a i₂ * fill2 f j)
          have hz2 := zmod2_add_self (∑ r : Rest, a r.1 * f r j)
          calc u j + a i₂ * fill2 f j + ∑ r : Rest, a r.1 * f r j +
                  a i₂ * fill2 f j + ∑ r : Rest, a r.1 * f r j
              = u j + (a i₂ * fill2 f j + a i₂ * fill2 f j) +
                  ((∑ r : Rest, a r.1 * f r j) + ∑ r : Rest, a r.1 * f r j) := by ring
            _ = u j := by rw [hz1, hz2, add_zero, add_zero]
        · funext j; simp only [xorQuery]
          rw [hsplit (build f) b j, h1, h2, hRestEq b j, hb1, zero_mul, zero_add, hb2, one_mul]
          simp only [fill2]; rw [add_assoc, zmod2_add_self, add_zero]⟩
      left_inv := fun ⟨R, hRa, hRb⟩ => by
        apply Subtype.ext; funext i
        have hR2 : R i₂ = fill2 (fun r => R r.1) := by
          funext j
          have hj : ∑ m : Fin k, b m * R m j = v j := congr_fun hRb j
          rw [hsplit R b j, hb1, zero_mul, zero_add, hb2, one_mul, ← hsumR] at hj
          simp only [fill2]; rw [← hj, add_assoc, zmod2_add_self, add_zero]
        have hR1 : R i₁ = fill1 (fun r => R r.1) := by
          funext j
          have hj : ∑ m : Fin k, a m * R m j = u j := congr_fun hRa j
          rw [hsplit R a j, ha1, one_mul, ← hsumR] at hj
          simp only [fill1, ← hR2]
          have hz1 := zmod2_add_self (a i₂ * R i₂ j)
          have hz2 := zmod2_add_self (∑ r : Rest, a r.1 * R r.1 j)
          calc R i₁ j
              = R i₁ j + (a i₂ * R i₂ j + a i₂ * R i₂ j) +
                  ((∑ r : Rest, a r.1 * R r.1 j) + ∑ r : Rest, a r.1 * R r.1 j) := by
                  rw [hz1, hz2, add_zero, add_zero]
            _ = (R i₁ j + a i₂ * R i₂ j + ∑ r : Rest, a r.1 * R r.1 j) +
                  a i₂ * R i₂ j + ∑ r : Rest, a r.1 * R r.1 j := by ring
            _ = u j + a i₂ * R i₂ j + ∑ r : Rest, a r.1 * R r.1 j := by rw [hj]
        by_cases hi1 : i = i₁
        · subst hi1; simp [build, hR1]
        · by_cases hi2 : i = i₂
          · subst hi2; simp [build, hi1, hR2]
          · simp [build, hi1, hi2]
      right_inv := fun f => by funext ⟨i, h1, h2⟩; simp [build, h1, h2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, card_vec2]
  have hcard : Fintype.card Rest = k - 2 := by
    have h1 : Fintype.card Rest = RestF.card := by
      rw [Fintype.card_subtype]; congr 1; ext i; simp [RestF, and_comm]
    have hi2 : i₂ ∈ univ.erase i₁ := mem_erase.mpr ⟨hne12.symm, mem_univ i₂⟩
    rw [h1, card_erase_of_mem hi2, card_erase_of_mem (mem_univ i₁), card_univ, Fintype.card_fin]
    omega
  rw [hcard]

theorem xorQuery_pair_fiber_card {k n : ℕ}
    (a b : Vec2 k) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u v : Vec2 n) :
    (univ.filter (fun R : Basis k n => xorQuery R a = u ∧ xorQuery R b = v)).card =
      (2 ^ n) ^ (k - 2) := by
  have hex_a : ∃ i : Fin k, a i = 1 := by
    by_contra h; push_neg at h; apply ha; funext i
    rcases zmod2_cases (a i) with hi | hi
    · exact hi
    · exact absurd hi (h i)
  have hex_b : ∃ i : Fin k, b i = 1 := by
    by_contra h; push_neg at h; apply hb; funext i
    rcases zmod2_cases (b i) with hi | hi
    · exact hi
    · exact absurd hi (h i)
  have hex_diff : ∃ i : Fin k, a i ≠ b i := by
    by_contra h; push_neg at h; exact hab (funext h)
  rcases hex_diff with ⟨i, hi⟩
  rcases zmod2_cases (a i) with hai | hai <;> rcases zmod2_cases (b i) with hbi | hbi
  · exact absurd (hai.trans hbi.symm) hi
  · rcases hex_a with ⟨i₁, hi₁⟩
    have hswap :
        univ.filter (fun R : Basis k n => xorQuery R a = u ∧ xorQuery R b = v) =
        univ.filter (fun R : Basis k n => xorQuery R b = v ∧ xorQuery R a = u) := by
      ext R; simp [and_comm]
    rw [hswap]
    exact xorQuery_pair_fiber_triang b a i i₁ hbi hai hi₁ v u
  · rcases hex_b with ⟨i₂, hi₂⟩
    exact xorQuery_pair_fiber_triang a b i i₂ hai hbi hi₂ u v
  · exact absurd (hai.trans hbi.symm) hi

theorem xorQuery_shifted_single_fiber_card {k n : ℕ}
    (a : Vec2 k) (ha : a ≠ 0) (c u : Vec2 n) :
    (univ.filter (fun R : Basis k n => xorQuery R a + c = u)).card = (2 ^ n) ^ (k - 1) := by
  have h : univ.filter (fun R : Basis k n => xorQuery R a + c = u) =
      univ.filter (fun R : Basis k n => xorQuery R a = u + c) := by
    ext R; simp [vec2_add_eq_iff]
  rw [h]; exact xorQuery_single_fiber_card a ha (u + c)

theorem xorQuery_shifted_pair_fiber_card {k n : ℕ}
    (a b : Vec2 k) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (c u v : Vec2 n) :
    (univ.filter (fun R : Basis k n => xorQuery R a + c = u ∧ xorQuery R b + c = v)).card =
      (2 ^ n) ^ (k - 2) := by
  have h : univ.filter (fun R : Basis k n => xorQuery R a + c = u ∧ xorQuery R b + c = v) =
      univ.filter (fun R : Basis k n => xorQuery R a = u + c ∧ xorQuery R b = v + c) := by
    ext R; simp [vec2_add_eq_iff]
  rw [h]; exact xorQuery_pair_fiber_card a b ha hb hab (u + c) (v + c)

theorem pairwise_indep_pm1_variance {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (hΩ : 0 < Fintype.card Ω) (S : Finset α) (X : α → Ω → ℚ) (μ : ℚ)
    (hsq : ∀ a ∈ S, ∀ ω : Ω, (X a ω) ^ 2 = 1)
    (hmean : ∀ a ∈ S, (∑ ω : Ω, X a ω) / (Fintype.card Ω : ℚ) = μ)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (∑ ω : Ω, X a ω * X b ω) / (Fintype.card Ω : ℚ) = μ ^ 2) :
    (∑ ω : Ω, (∑ a ∈ S, X a ω - (S.card : ℚ) * μ) ^ 2) / (Fintype.card Ω : ℚ) =
      (S.card : ℚ) * (1 - μ ^ 2) := by
  have hN : (Fintype.card Ω : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hΩ)
  have hsum1 : ∑ ω : Ω, ∑ a ∈ S, X a ω = (Fintype.card Ω : ℚ) * ((S.card : ℚ) * μ) := by
    rw [sum_comm]
    calc ∑ a ∈ S, ∑ ω : Ω, X a ω
        = ∑ _a ∈ S, (Fintype.card Ω : ℚ) * μ := sum_congr rfl (fun a ha => by
            have h := hmean a ha; rwa [div_eq_iff hN, mul_comm] at h)
      _ = (Fintype.card Ω : ℚ) * ((S.card : ℚ) * μ) := by rw [sum_const, nsmul_eq_mul]; ring
  have hsum2 :
      ∑ ω : Ω, (∑ a ∈ S, X a ω) ^ 2 =
        (Fintype.card Ω : ℚ) * ((S.card : ℚ) + (S.card : ℚ) * ((S.card : ℚ) - 1) * μ ^ 2) := by
    calc ∑ ω : Ω, (∑ a ∈ S, X a ω) ^ 2
        = ∑ ω : Ω, ∑ a ∈ S, ∑ b ∈ S, X a ω * X b ω := sum_congr rfl (fun ω _ => by
            rw [sq, sum_mul]; exact sum_congr rfl (fun a _ => mul_sum _ _ _))
      _ = ∑ a ∈ S, ∑ b ∈ S, ∑ ω : Ω, X a ω * X b ω := by
            rw [sum_comm]; exact sum_congr rfl (fun a _ => sum_comm)
      _ = ∑ a ∈ S, ∑ b ∈ S,
            (if a = b then (Fintype.card Ω : ℚ) else (Fintype.card Ω : ℚ) * μ ^ 2) := by
            refine sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => ?_))
            by_cases hab : a = b
            · subst hab; simp only [ite_true]
              calc ∑ ω : Ω, X a ω * X a ω
                  = ∑ ω : Ω, (X a ω) ^ 2 := sum_congr rfl (fun ω _ => (sq _).symm)
                _ = ∑ _ω : Ω, (1 : ℚ) := sum_congr rfl (fun ω _ => hsq a ha ω)
                _ = (Fintype.card Ω : ℚ) := by simp
            · simp only [hab, ite_false]
              have h := hpair a ha b hb hab; rwa [div_eq_iff hN, mul_comm] at h
      _ = ∑ a ∈ S, ((Fintype.card Ω : ℚ) + ((S.card : ℚ) - 1) * ((Fintype.card Ω : ℚ) * μ ^ 2)) := by
            refine sum_congr rfl (fun a ha => ?_)
            rw [← add_sum_erase _ _ ha]; simp only [ite_true]; congr 1
            calc ∑ b ∈ S.erase a,
                    (if a = b then (Fintype.card Ω : ℚ) else (Fintype.card Ω : ℚ) * μ ^ 2)
                = ∑ _b ∈ S.erase a, (Fintype.card Ω : ℚ) * μ ^ 2 := sum_congr rfl (fun b hb => by
                    have hne : a ≠ b := Ne.symm (mem_erase.mp hb).1; simp [hne])
              _ = ((S.card : ℚ) - 1) * ((Fintype.card Ω : ℚ) * μ ^ 2) := by
                    rw [sum_const, nsmul_eq_mul, card_erase_of_mem ha]
                    rw [Nat.cast_sub (one_le_card.mpr ⟨a, ha⟩)]; simp
      _ = (Fintype.card Ω : ℚ) * ((S.card : ℚ) + (S.card : ℚ) * ((S.card : ℚ) - 1) * μ ^ 2) := by
            rw [sum_const, nsmul_eq_mul]; ring
  have hexpand :
      ∑ ω : Ω, (∑ a ∈ S, X a ω - (S.card : ℚ) * μ) ^ 2 =
        (∑ ω : Ω, (∑ a ∈ S, X a ω) ^ 2) -
        2 * ((S.card : ℚ) * μ) * (∑ ω : Ω, ∑ a ∈ S, X a ω) +
        (Fintype.card Ω : ℚ) * ((S.card : ℚ) * μ) ^ 2 := by
    calc ∑ ω : Ω, (∑ a ∈ S, X a ω - (S.card : ℚ) * μ) ^ 2
        = ∑ ω : Ω, ((∑ a ∈ S, X a ω) ^ 2 -
            2 * ((S.card : ℚ) * μ) * (∑ a ∈ S, X a ω) + ((S.card : ℚ) * μ) ^ 2) :=
            sum_congr rfl (fun ω _ => by ring)
      _ = (∑ ω : Ω, (∑ a ∈ S, X a ω) ^ 2) -
            2 * ((S.card : ℚ) * μ) * (∑ ω : Ω, ∑ a ∈ S, X a ω) +
            (Fintype.card Ω : ℚ) * ((S.card : ℚ) * μ) ^ 2 := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [hexpand, hsum1, hsum2]; field_simp [hN]; ring

theorem chebyshev_majority_error {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (hΩ : 0 < Fintype.card Ω) (S : Finset α) (hS : 0 < S.card)
    (X : α → Ω → ℚ) (μ : ℚ) (hμ : 0 < μ)
    (hsq : ∀ a ∈ S, ∀ ω : Ω, (X a ω) ^ 2 = 1)
    (hmean : ∀ a ∈ S, (∑ ω : Ω, X a ω) / (Fintype.card Ω : ℚ) = μ)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (∑ ω : Ω, X a ω * X b ω) / (Fintype.card Ω : ℚ) = μ ^ 2) :
    ((univ.filter (fun ω : Ω => ∑ a ∈ S, X a ω ≤ 0)).card : ℚ) / (Fintype.card Ω : ℚ) ≤
      (1 - μ ^ 2) / ((S.card : ℚ) * μ ^ 2) := by
  have hNpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := Nat.cast_pos.mpr hΩ
  have hMpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hS
  have hMμ : 0 < (S.card : ℚ) * μ := mul_pos hMpos hμ
  let Bad := univ.filter (fun ω : Ω => ∑ a ∈ S, X a ω ≤ 0)
  have hmarkov :
      (Bad.card : ℚ) * ((S.card : ℚ) * μ) ^ 2 ≤
        ∑ ω : Ω, (∑ a ∈ S, X a ω - (S.card : ℚ) * μ) ^ 2 := by
    calc (Bad.card : ℚ) * ((S.card : ℚ) * μ) ^ 2
        = ∑ _ω ∈ Bad, ((S.card : ℚ) * μ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Bad, (∑ a ∈ S, X a ω - (S.card : ℚ) * μ) ^ 2 := sum_le_sum (fun ω hω => by
            have hle0 : ∑ a ∈ S, X a ω ≤ 0 := (mem_filter.mp hω).2; nlinarith)
      _ ≤ ∑ ω : Ω, (∑ a ∈ S, X a ω - (S.card : ℚ) * μ) ^ 2 :=
            sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hvar := pairwise_indep_pm1_variance hΩ S X μ hsq hmean hpair
  have hvar' : ∑ ω : Ω, (∑ a ∈ S, X a ω - (S.card : ℚ) * μ) ^ 2 =
      (Fintype.card Ω : ℚ) * ((S.card : ℚ) * (1 - μ ^ 2)) := by
    rw [div_eq_iff (ne_of_gt hNpos)] at hvar; linarith
  rw [hvar'] at hmarkov
  rw [div_le_div_iff₀ hNpos (by positivity)]
  have hsimp : (Bad.card : ℚ) * ((S.card : ℚ) * μ ^ 2) * (S.card : ℚ) ≤
      (1 - μ ^ 2) * (Fintype.card Ω : ℚ) * (S.card : ℚ) := by nlinarith
  nlinarith

theorem chebyshev_majority_error_le_inv {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (hΩ : 0 < Fintype.card Ω) (S : Finset α) (hS : 0 < S.card)
    (X : α → Ω → ℚ) (μ : ℚ) (hμ : 0 < μ)
    (hsq : ∀ a ∈ S, ∀ ω : Ω, (X a ω) ^ 2 = 1)
    (hmean : ∀ a ∈ S, (∑ ω : Ω, X a ω) / (Fintype.card Ω : ℚ) = μ)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (∑ ω : Ω, X a ω * X b ω) / (Fintype.card Ω : ℚ) = μ ^ 2) :
    ((univ.filter (fun ω : Ω => ∑ a ∈ S, X a ω ≤ 0)).card : ℚ) / (Fintype.card Ω : ℚ) ≤
      1 / ((S.card : ℚ) * μ ^ 2) := by
  have h1 := chebyshev_majority_error hΩ S hS X μ hμ hsq hmean hpair
  have hMpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hS
  have hden : 0 < (S.card : ℚ) * μ ^ 2 := by positivity
  exact le_trans h1 (div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hden))

/-! ### Explicit Goldreich-Levin Subset-XOR Majority-Vote Extractor -/

def nonZeroMasks (k : ℕ) : Finset (Vec2 k) := univ.erase 0

lemma nonZeroMasks_card (k : ℕ) : (nonZeroMasks k).card = 2 ^ k - 1 := by
  rw [nonZeroMasks, card_erase_of_mem (mem_univ 0), card_univ, card_vec2]

def glVote {k n : ℕ} (P : Vec2 n → ZMod 2) (x : Vec2 n) (j : Fin n)
    (a : Vec2 k) (R : Basis k n) : ℚ :=
  signBit (P (xorQuery R a + basisVec j) + dot2 x (xorQuery R a + basisVec j))

def glBitScore {k n : ℕ} (P : Vec2 n → ZMod 2) (R : Basis k n)
    (g : Vec2 k) (j : Fin n) : ℚ :=
  ∑ a ∈ nonZeroMasks k, signBit (P (xorQuery R a + basisVec j) + ∑ i : Fin k, a i * g i)

def glRecoverBit {k n : ℕ} (P : Vec2 n → ZMod 2) (R : Basis k n)
    (g : Vec2 k) (j : Fin n) : ZMod 2 :=
  if 0 < glBitScore P R g j then 0 else 1

def glRecoverVec {k n : ℕ} (P : Vec2 n → ZMod 2) (R : Basis k n) (g : Vec2 k) : Vec2 n :=
  fun j => glRecoverBit P R g j

def trueInner {k n : ℕ} (x : Vec2 n) (R : Basis k n) : Vec2 k :=
  fun i => dot2 x (R i)

lemma signBit_mul_glBitScore {k n : ℕ} (P : Vec2 n → ZMod 2) (x : Vec2 n)
    (R : Basis k n) (j : Fin n) :
    signBit (x j) * glBitScore P R (trueInner x R) j =
      ∑ a ∈ nonZeroMasks k, glVote P x j a R := by
  simp only [glBitScore, glVote, trueInner, mul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [← signBit_add]; congr 1
  rw [(dot2_xorQuery x R a).symm, dot2_add_right, dot2_basisVec_right]; ring

lemma glRecoverBit_eq_of_sum_pos {k n : ℕ} (P : Vec2 n → ZMod 2) (x : Vec2 n)
    (R : Basis k n) (j : Fin n) (hpos : 0 < ∑ a ∈ nonZeroMasks k, glVote P x j a R) :
    glRecoverBit P R (trueInner x R) j = x j := by
  rw [← signBit_mul_glBitScore] at hpos
  simp only [glRecoverBit]
  rcases zmod2_cases (x j) with hx | hx
  · rw [hx, signBit_zero, one_mul] at hpos; rw [hx, if_pos hpos]
  · rw [hx, signBit_one, neg_one_mul] at hpos
    have hneg : ¬ (0 < glBitScore P R (trueInner x R) j) := by linarith
    rw [hx, if_neg hneg]

private lemma sum_signBit_xor_eq {n : ℕ} (P : Vec2 n → ZMod 2) (x : Vec2 n) :
    ∑ u : Vec2 n, signBit (P u + dot2 x u) = (2 : ℚ) ^ n * (2 * predAdv P x) := by
  have h2ne : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [predAdv_eq_fHat_div_two]
  simp only [fHat, Function.comp_apply, chi]
  have hmul : ∑ u : Vec2 n, signBit (P u + dot2 x u) =
      ∑ u : Vec2 n, signBit (P u) * signBit (dot2 x u) :=
    sum_congr rfl (fun u _ => signBit_add _ _)
  rw [hmul]; field_simp [h2ne]

lemma glVote_mean {k n : ℕ} (hk : 1 ≤ k) (P : Vec2 n → ZMod 2) (x : Vec2 n) (j : Fin n)
    {a : Vec2 k} (ha : a ∈ nonZeroMasks k) :
    (∑ R : Basis k n, glVote P x j a R) / (Fintype.card (Basis k n) : ℚ) = 2 * predAdv P x := by
  have hane : a ≠ 0 := (mem_erase.mp ha).1
  have hcardR : (Fintype.card (Basis k n) : ℚ) = ((2 : ℚ) ^ n) ^ k := by
    rw [Fintype.card_fun, card_vec2, Fintype.card_fin]; push_cast; rfl
  have h2ne : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hpart := sum_fiberwise_of_maps_to (s := (univ : Finset (Basis k n)))
    (t := (univ : Finset (Vec2 n))) (g := fun R => xorQuery R a + basisVec j)
    (f := fun R => glVote P x j a R) (fun _ _ => mem_univ _)
  have hfiber : ∑ R : Basis k n, glVote P x j a R =
      ((2 : ℚ) ^ n) ^ (k - 1) * ∑ u : Vec2 n, signBit (P u + dot2 x u) := by
    rw [← hpart]
    calc ∑ u : Vec2 n, ∑ R ∈ univ.filter (fun R => xorQuery R a + basisVec j = u), glVote P x j a R
        = ∑ u : Vec2 n, ((univ.filter (fun R => xorQuery R a + basisVec j = u)).card : ℚ) *
            signBit (P u + dot2 x u) := sum_congr rfl (fun u _ => by
              have hc : ∑ R ∈ univ.filter (fun R => xorQuery R a + basisVec j = u), glVote P x j a R =
                  ∑ _R ∈ univ.filter (fun R => xorQuery R a + basisVec j = u),
                    signBit (P u + dot2 x u) :=
                sum_congr rfl (fun R hR => by simp [glVote, (mem_filter.mp hR).2])
              rw [hc, sum_const, nsmul_eq_mul])
      _ = ∑ u : Vec2 n, ((2 : ℚ) ^ n) ^ (k - 1) * signBit (P u + dot2 x u) :=
            sum_congr rfl (fun u _ => by
              rw [xorQuery_shifted_single_fiber_card a hane (basisVec j) u]; push_cast; rfl)
      _ = ((2 : ℚ) ^ n) ^ (k - 1) * ∑ u : Vec2 n, signBit (P u + dot2 x u) := (mul_sum _ _ _).symm
  rw [hfiber, sum_signBit_xor_eq, hcardR]
  have hpow : ((2 : ℚ) ^ n) ^ k = ((2 : ℚ) ^ n) ^ (k - 1) * (2 : ℚ) ^ n := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hpow]
  have hpow1 : ((2 : ℚ) ^ n) ^ (k - 1) ≠ 0 := pow_ne_zero _ h2ne
  field_simp [hpow1, h2ne]

lemma glVote_pair_mean {k n : ℕ} (hk : 2 ≤ k) (P : Vec2 n → ZMod 2) (x : Vec2 n) (j : Fin n)
    {a b : Vec2 k} (ha : a ∈ nonZeroMasks k) (hb : b ∈ nonZeroMasks k) (hab : a ≠ b) :
    (∑ R : Basis k n, glVote P x j a R * glVote P x j b R) / (Fintype.card (Basis k n) : ℚ) =
      (2 * predAdv P x) ^ 2 := by
  have hane : a ≠ 0 := (mem_erase.mp ha).1
  have hbne : b ≠ 0 := (mem_erase.mp hb).1
  have hcardR : (Fintype.card (Basis k n) : ℚ) = ((2 : ℚ) ^ n) ^ k := by
    rw [Fintype.card_fun, card_vec2, Fintype.card_fin]; push_cast; rfl
  have h2ne : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  let Φ (u : Vec2 n) : ℚ := signBit (P u + dot2 x u)
  have hpart := sum_fiberwise_of_maps_to (s := (univ : Finset (Basis k n)))
    (t := (univ : Finset (Vec2 n × Vec2 n)))
    (g := fun R => (xorQuery R a + basisVec j, xorQuery R b + basisVec j))
    (f := fun R => glVote P x j a R * glVote P x j b R) (fun _ _ => mem_univ _)
  have hfiber : ∑ R : Basis k n, glVote P x j a R * glVote P x j b R =
      ((2 : ℚ) ^ n) ^ (k - 2) * (∑ u : Vec2 n, Φ u) ^ 2 := by
    rw [← hpart]
    calc ∑ uv : Vec2 n × Vec2 n,
            ∑ R ∈ univ.filter (fun R => (xorQuery R a + basisVec j, xorQuery R b + basisVec j) = uv),
              glVote P x j a R * glVote P x j b R
        = ∑ uv : Vec2 n × Vec2 n,
            ((univ.filter (fun R => xorQuery R a + basisVec j = uv.1 ∧
              xorQuery R b + basisVec j = uv.2)).card : ℚ) * (Φ uv.1 * Φ uv.2) := by
            refine sum_congr rfl (fun uv _ => ?_)
            let F := univ.filter (fun R : Basis k n =>
              xorQuery R a + basisVec j = uv.1 ∧ xorQuery R b + basisVec j = uv.2)
            have hfilt :
                univ.filter (fun R => (xorQuery R a + basisVec j, xorQuery R b + basisVec j) = uv) = F := by
              ext R; simp [F, Prod.ext_iff]
            rw [hfilt]
            have hc : ∑ R ∈ F, glVote P x j a R * glVote P x j b R = ∑ _R ∈ F, (Φ uv.1 * Φ uv.2) :=
              sum_congr rfl (fun R hR => by
                rcases (mem_filter.mp hR).2 with ⟨hu, hv⟩; simp [glVote, Φ, hu, hv])
            rw [hc, sum_const, nsmul_eq_mul]
      _ = ∑ uv : Vec2 n × Vec2 n, ((2 : ℚ) ^ n) ^ (k - 2) * (Φ uv.1 * Φ uv.2) :=
            sum_congr rfl (fun uv _ => by
              rw [xorQuery_shifted_pair_fiber_card a b hane hbne hab (basisVec j) uv.1 uv.2]
              push_cast; rfl)
      _ = ((2 : ℚ) ^ n) ^ (k - 2) * (∑ u : Vec2 n, Φ u) ^ 2 := by
            rw [← mul_sum]; congr 1
            rw [Fintype.sum_prod_type, sq, sum_mul]
            exact sum_congr rfl (fun u _ => (mul_sum univ Φ (Φ u)).symm)
  rw [hfiber, sum_signBit_xor_eq, hcardR]
  have hpow : ((2 : ℚ) ^ n) ^ k = ((2 : ℚ) ^ n) ^ (k - 2) * ((2 : ℚ) ^ n) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hpow]
  have hpow2 : ((2 : ℚ) ^ n) ^ (k - 2) ≠ 0 := pow_ne_zero _ h2ne
  field_simp [hpow2, h2ne]

theorem gl_single_bit_error_bound {k n : ℕ} (hk : 2 ≤ k) (P : Vec2 n → ZMod 2)
    (x : Vec2 n) (j : Fin n) {ε : ℚ} (hε : 0 < ε) (hadv : ε ≤ predAdv P x) :
    ((univ.filter (fun R : Basis k n => glRecoverBit P R (trueInner x R) j ≠ x j)).card : ℚ) /
      (Fintype.card (Basis k n) : ℚ) ≤ 1 / (4 * ((2 ^ k - 1 : ℕ) : ℚ) * ε ^ 2) := by
  have hΩ : 0 < Fintype.card (Basis k n) := Fintype.card_pos
  have hS : 0 < (nonZeroMasks k).card := by
    rw [nonZeroMasks_card]
    have h4 : 4 ≤ 2 ^ k := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hk)
    omega
  have hsub :
      univ.filter (fun R : Basis k n => glRecoverBit P R (trueInner x R) j ≠ x j) ⊆
      univ.filter (fun R : Basis k n => ∑ a ∈ nonZeroMasks k, glVote P x j a R ≤ 0) := by
    intro R hR; simp only [mem_filter, mem_univ, true_and] at hR ⊢
    by_contra hpos; push_neg at hpos
    exact hR (glRecoverBit_eq_of_sum_pos P x R j hpos)
  have hcheb := chebyshev_majority_error_le_inv hΩ (nonZeroMasks k) hS
    (fun a R => glVote P x j a R) (2 * predAdv P x) (by linarith)
    (fun _ _ _ => signBit_sq _)
    (fun a ha => glVote_mean (by omega) P x j ha)
    (fun a ha b hb hab => glVote_pair_mean hk P x j ha hb hab)
  have hcardle :
      ((univ.filter (fun R : Basis k n => glRecoverBit P R (trueInner x R) j ≠ x j)).card : ℚ) /
        (Fintype.card (Basis k n) : ℚ) ≤
      ((univ.filter (fun R : Basis k n => ∑ a ∈ nonZeroMasks k, glVote P x j a R ≤ 0)).card : ℚ) /
        (Fintype.card (Basis k n) : ℚ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (Nat.cast_nonneg _)
  refine le_trans hcardle (le_trans hcheb ?_)
  rw [nonZeroMasks_card]
  have hMpos : (0 : ℚ) < ((2 ^ k - 1 : ℕ) : ℚ) := by
    rw [← nonZeroMasks_card]; exact Nat.cast_pos.mpr hS
  have h2adv : 0 < 2 * predAdv P x := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : 4 * ε ^ 2 ≤ (2 * predAdv P x) ^ 2 := by nlinarith
  nlinarith

theorem gl_full_vec_recovery_bound {k n : ℕ} (hk : 2 ≤ k) (P : Vec2 n → ZMod 2)
    (x : Vec2 n) {ε : ℚ} (hε : 0 < ε) (hadv : ε ≤ predAdv P x) :
    1 - (n : ℚ) / (4 * ((2 ^ k - 1 : ℕ) : ℚ) * ε ^ 2) ≤
      ((univ.filter (fun R : Basis k n => glRecoverVec P R (trueInner x R) = x)).card : ℚ) /
        (Fintype.card (Basis k n) : ℚ) := by
  have hNpos : (0 : ℚ) < (Fintype.card (Basis k n) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  set N : ℚ := (Fintype.card (Basis k n) : ℚ)
  let Good := univ.filter (fun R : Basis k n => glRecoverVec P R (trueInner x R) = x)
  let Bad := univ.filter (fun R : Basis k n => glRecoverVec P R (trueInner x R) ≠ x)
  let BadBit (j : Fin n) := univ.filter (fun R : Basis k n => glRecoverBit P R (trueInner x R) j ≠ x j)
  have hcompl : Good.card + Bad.card = Fintype.card (Basis k n) := by
    have hdisj : Disjoint Good Bad := disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hun : Good ∪ Bad = univ := by
      ext R; simp only [Good, Bad, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
    rw [← card_union_of_disjoint hdisj, hun, card_univ]
  have hunion : Bad ⊆ univ.biUnion BadBit := by
    intro R hR; simp only [Bad, mem_filter, mem_univ, true_and] at hR
    have hex : ∃ j : Fin n, glRecoverBit P R (trueInner x R) j ≠ x j := by
      by_contra hall; push_neg at hall; exact hR (funext hall)
    rcases hex with ⟨j, hj⟩
    exact mem_biUnion.mpr ⟨j, mem_univ j, by simp [BadBit, hj]⟩
  have hbad_le : (Bad.card : ℚ) / N ≤ (n : ℚ) / (4 * ((2 ^ k - 1 : ℕ) : ℚ) * ε ^ 2) := by
    calc (Bad.card : ℚ) / N
        ≤ ((univ.biUnion BadBit).card : ℚ) / N :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hunion)) (le_of_lt hNpos)
      _ ≤ (∑ j : Fin n, ((BadBit j).card : ℚ)) / N :=
            div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (le_of_lt hNpos)
      _ = ∑ j : Fin n, ((BadBit j).card : ℚ) / N := sum_div _ _ _
      _ ≤ ∑ _j : Fin n, 1 / (4 * ((2 ^ k - 1 : ℕ) : ℚ) * ε ^ 2) :=
            sum_le_sum (fun j _ => gl_single_bit_error_bound hk P x j hε hadv)
      _ = (n : ℚ) / (4 * ((2 ^ k - 1 : ℕ) : ℚ) * ε ^ 2) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcomplQ : (Good.card : ℚ) / N + (Bad.card : ℚ) / N = 1 := by
    rw [← add_div, ← Nat.cast_add, hcompl, div_self (ne_of_gt hNpos)]
  linarith

theorem gl_full_vec_recovery_abs {k n : ℕ} (hk : 2 ≤ k) (P : Vec2 n → ZMod 2)
    (x : Vec2 n) {ε : ℚ} (hε : 0 < ε) (hadv : ε ≤ |predAdv P x|) :
    ∃ b : ZMod 2,
      1 - (n : ℚ) / (4 * ((2 ^ k - 1 : ℕ) : ℚ) * ε ^ 2) ≤
        ((univ.filter (fun R : Basis k n =>
            glRecoverVec (fun s => b + P s) R (trueInner x R) = x)).card : ℚ) /
          (Fintype.card (Basis k n) : ℚ) := by
  by_cases hsign : 0 ≤ predAdv P x
  · refine ⟨0, ?_⟩
    have h0 : (fun s => (0 : ZMod 2) + P s) = P := by funext s; simp
    rw [h0]; rw [abs_of_nonneg hsign] at hadv
    exact gl_full_vec_recovery_bound hk P x hε hadv
  · refine ⟨1, ?_⟩
    rw [abs_of_neg (lt_of_not_ge hsign)] at hadv
    exact gl_full_vec_recovery_bound hk (fun s => 1 + P s) x hε (by rw [predAdv_complement]; exact hadv)

/-! ## Section 4: Binary Scalar Encoding `bitsOf` & Shoup GGM Hard-Core Bit Barrier -/

def bitsOf (r n : ℕ) (x : ZMod r) : Vec2 n :=
  fun j => (((x.val / 2 ^ j.val) % 2 : ℕ) : ZMod 2)

def vecToNat {n : ℕ} (v : Vec2 n) : ℕ :=
  ∑ j : Fin n, (v j).val * 2 ^ j.val

private lemma nat_bits_reconstruct : ∀ (n a : ℕ), a < 2 ^ n →
    ∑ j : Fin n, ((a / 2 ^ j.val) % 2) * 2 ^ j.val = a
  | 0, a, ha => by simp at ha; simp [ha]
  | n + 1, a, ha => by
      rw [Fin.sum_univ_succ]
      have hdiv : a / 2 < 2 ^ n := by rw [pow_succ'] at ha; omega
      have ih := nat_bits_reconstruct n (a / 2) hdiv
      have htail :
          ∑ j : Fin n, ((a / 2 ^ (j.val + 1)) % 2) * 2 ^ (j.val + 1) = 2 * (a / 2) := by
        calc ∑ j : Fin n, ((a / 2 ^ (j.val + 1)) % 2) * 2 ^ (j.val + 1)
            = ∑ j : Fin n, 2 * ((((a / 2) / 2 ^ j.val) % 2) * 2 ^ j.val) :=
                sum_congr rfl (fun j _ => by rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring)
          _ = 2 * ∑ j : Fin n, (((a / 2) / 2 ^ j.val) % 2) * 2 ^ j.val := (mul_sum _ _ _).symm
          _ = 2 * (a / 2) := by rw [ih]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
      rw [htail]; omega

theorem vecToNat_bitsOf {r n : ℕ} (hr : 0 < r) (hrn : r ≤ 2 ^ n) (x : ZMod r) :
    vecToNat (bitsOf r n x) = x.val := by
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hlt : x.val < 2 ^ n := lt_of_lt_of_le (ZMod.val_lt x) hrn
  simp only [vecToNat, bitsOf]
  have hval : ∀ j : Fin n, ((((x.val / 2 ^ j.val) % 2 : ℕ) : ZMod 2)).val = (x.val / 2 ^ j.val) % 2 :=
    fun j => by rw [ZMod.val_natCast, Nat.mod_mod]
  simp_rw [hval]
  exact nat_bits_reconstruct n x.val hlt

theorem vecToZMod_bitsOf {r n : ℕ} (hr : 0 < r) (hrn : r ≤ 2 ^ n) (x : ZMod r) :
    (vecToNat (bitsOf r n x) : ZMod r) = x := by
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  rw [vecToNat_bitsOf hr hrn x, ZMod.natCast_zmod_val]

theorem bitsOf_injective {r n : ℕ} (hr : 0 < r) (hrn : r ≤ 2 ^ n) :
    Function.Injective (bitsOf r n) := by
  intro x y hxy
  have h1 := vecToZMod_bitsOf hr hrn x
  have h2 := vecToZMod_bitsOf hr hrn y
  rw [hxy] at h1; exact h1.symm.trans h2

def glRecoverScalar {k n : ℕ} (r : ℕ) (P : Vec2 n → ZMod 2)
    (R : Basis k n) (g : Vec2 k) : ZMod r :=
  (vecToNat (glRecoverVec P R g) : ZMod r)

theorem gl_scalar_recovery_bound {r k n : ℕ} (hr : 0 < r) (hrn : r ≤ 2 ^ n) (hk : 2 ≤ k)
    (P : Vec2 n → ZMod 2) (x : ZMod r) {ε : ℚ} (hε : 0 < ε)
    (hadv : ε ≤ predAdv P (bitsOf r n x)) :
    1 - (n : ℚ) / (4 * ((2 ^ k - 1 : ℕ) : ℚ) * ε ^ 2) ≤
      ((univ.filter (fun R : Basis k n =>
          glRecoverScalar r P R (trueInner (bitsOf r n x) R) = x)).card : ℚ) /
        (Fintype.card (Basis k n) : ℚ) := by
  refine le_trans (gl_full_vec_recovery_bound hk P (bitsOf r n x) hε hadv) ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr; apply card_le_card
  intro R hR; simp only [mem_filter, mem_univ, true_and] at hR ⊢
  simp only [glRecoverScalar, hR]; exact vecToZMod_bitsOf hr hrn x

/-! ### Self-Contained Shoup Prime-Order GGM Lower Bound and GL Composition -/

abbrev LinForm (r : ℕ) := ZMod r × ZMod r

def evalLin {r : ℕ} (f : LinForm r) (x : ZMod r) : ZMod r := f.1 + f.2 * x

lemma evalLin_eq_unique {r : ℕ} [Fact (Nat.Prime r)] {f g : LinForm r} (hfg : f ≠ g) :
    (univ.filter (fun x : ZMod r => evalLin f x = evalLin g x)).card ≤ 1 := by
  by_cases h2 : f.2 = g.2
  · have h1 : f.1 ≠ g.1 := fun h => hfg (Prod.ext h h2)
    have hemp : univ.filter (fun x : ZMod r => evalLin f x = evalLin g x) = ∅ := by
      ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, evalLin, h2]
      intro heq; exact h1 (add_right_cancel heq)
    rw [hemp]; simp
  · have hsub : f.2 - g.2 ≠ 0 := sub_ne_zero.mpr h2
    have huniq : univ.filter (fun x : ZMod r => evalLin f x = evalLin g x) ⊆
        {(g.1 - f.1) / (f.2 - g.2)} := by
      intro x hx
      have heq : f.1 + f.2 * x = g.1 + g.2 * x := (mem_filter.mp hx).2
      have hmul : (f.2 - g.2) * x = g.1 - f.1 := by
        calc (f.2 - g.2) * x = (f.1 + f.2 * x) - (f.1 + g.2 * x) := by ring
          _ = (g.1 + g.2 * x) - (f.1 + g.2 * x) := by rw [heq]
          _ = g.1 - f.1 := by ring
      have hxeq : x = (g.1 - f.1) / (f.2 - g.2) := by rw [eq_div_iff hsub, mul_comm]; exact hmul
      simp [hxeq]
    exact le_trans (card_le_card huniq) (by simp)

structure PrimeGGMAlgo (r q : ℕ) where
  forms : Fin (q + 2) → LinForm r
  solve : ZMod r → ZMod r
  defaultOut : ZMod r
  const_outside_bad :
    ∀ x : ZMod r,
      (∀ i j : Fin (q + 2), forms i ≠ forms j → evalLin (forms i) x ≠ evalLin (forms j) x) →
      solve x = defaultOut

def ggmBadPoints {r q : ℕ} [NeZero r] (A : PrimeGGMAlgo r q) : Finset (ZMod r) :=
  univ.filter (fun x : ZMod r =>
    ∃ i j : Fin (q + 2), A.forms i ≠ A.forms j ∧ evalLin (A.forms i) x = evalLin (A.forms j) x)

lemma card_unordered_pairs (m : ℕ) :
    (univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card = Nat.choose m 2 := by
  have hbij :
      (univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card =
      ((univ : Finset (Fin m)).powersetCard 2).card := by
    refine card_bij (fun p _ => ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
    · intro p hp; rw [mem_powersetCard]
      exact ⟨subset_univ _, card_pair (ne_of_lt (mem_filter.mp hp).2)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 < p₁.2 := (mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) :=
        heq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hm1 hm2
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22 <;> first | exact Prod.ext h11 h22 | omega
    · intro s hs; rw [mem_powersetCard] at hs
      rcases card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [hlt], rfl⟩
      · exact ⟨(b, a), by simp [hgt], pair_comm b a⟩
  rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]

lemma ggmBadPoints_card_le {r q : ℕ} [Fact (Nat.Prime r)] (A : PrimeGGMAlgo r q) :
    (ggmBadPoints A).card ≤ Nat.choose (q + 2) 2 := by
  let Pairs := univ.filter (fun p : Fin (q + 2) × Fin (q + 2) => p.1 < p.2)
  let PairBad (p : Fin (q + 2) × Fin (q + 2)) : Finset (ZMod r) :=
    if A.forms p.1 ≠ A.forms p.2 then
      univ.filter (fun x : ZMod r => evalLin (A.forms p.1) x = evalLin (A.forms p.2) x)
    else ∅
  have hsub : ggmBadPoints A ⊆ Pairs.biUnion PairBad := by
    intro x hx
    rcases (mem_filter.mp hx).2 with ⟨i, j, hne, heq⟩
    have hij : i ≠ j := fun h => by subst h; exact hne rfl
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact mem_biUnion.mpr ⟨(i, j), by simp [Pairs, hlt], by simp [PairBad, hne, heq]⟩
    · exact mem_biUnion.mpr ⟨(j, i), by simp [Pairs, hgt], by simp [PairBad, hne.symm, heq.symm]⟩
  calc (ggmBadPoints A).card
      ≤ (Pairs.biUnion PairBad).card := card_le_card hsub
    _ ≤ ∑ p ∈ Pairs, (PairBad p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ Pairs, 1 := sum_le_sum (fun p _ => by
          simp only [PairBad]; split_ifs with hne; exact evalLin_eq_unique hne; simp)
    _ = Nat.choose (q + 2) 2 := by simp [Pairs, card_unordered_pairs]

theorem shoup_prime_ggm_bound {r q : ℕ} [Fact (Nat.Prime r)] (A : PrimeGGMAlgo r q) :
    ((univ.filter (fun x : ZMod r => A.solve x = x)).card : ℚ) / (r : ℚ) ≤
      (1 + (Nat.choose (q + 2) 2 : ℚ)) / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hsub : univ.filter (fun x : ZMod r => A.solve x = x) ⊆ insert A.defaultOut (ggmBadPoints A) := by
    intro x hx
    have hsol : A.solve x = x := (mem_filter.mp hx).2
    by_cases hbad : x ∈ ggmBadPoints A
    · exact mem_insert_of_mem hbad
    · have hclean : ∀ i j : Fin (q + 2),
          A.forms i ≠ A.forms j → evalLin (A.forms i) x ≠ evalLin (A.forms j) x :=
        fun i j hne heq => hbad (mem_filter.mpr ⟨mem_univ x, i, j, hne, heq⟩)
      have hdef := A.const_outside_bad x hclean
      rw [hsol] at hdef; exact mem_insert.mpr (Or.inl hdef)
  have hcard : (univ.filter (fun x : ZMod r => A.solve x = x)).card ≤ 1 + Nat.choose (q + 2) 2 := by
    calc (univ.filter (fun x : ZMod r => A.solve x = x)).card
        ≤ (insert A.defaultOut (ggmBadPoints A)).card := card_le_card hsub
      _ ≤ (ggmBadPoints A).card + 1 := card_insert_le _ _
      _ ≤ Nat.choose (q + 2) 2 + 1 := Nat.add_le_add_right (ggmBadPoints_card_le A) 1
      _ = 1 + Nat.choose (q + 2) 2 := Nat.add_comm _ _
  apply div_le_div_of_nonneg_right _ (le_of_lt hrpos)
  exact_mod_cast hcard

theorem shoup_randomized_ggm_bound {r q : ℕ} [Fact (Nat.Prime r)]
    {Ω : Type*} [Fintype Ω] (hΩ : 0 < Fintype.card Ω) (A : Ω → PrimeGGMAlgo r q) :
    (∑ ω : Ω, ((univ.filter (fun x : ZMod r => (A ω).solve x = x)).card : ℚ)) /
        ((Fintype.card Ω : ℚ) * (r : ℚ)) ≤
      (1 + (Nat.choose (q + 2) 2 : ℚ)) / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hNpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := Nat.cast_pos.mpr hΩ
  have hsum :
      ∑ ω : Ω, ((univ.filter (fun x : ZMod r => (A ω).solve x = x)).card : ℚ) ≤
        (Fintype.card Ω : ℚ) * (1 + (Nat.choose (q + 2) 2 : ℚ)) := by
    calc ∑ ω : Ω, ((univ.filter (fun x : ZMod r => (A ω).solve x = x)).card : ℚ)
        ≤ ∑ _ω : Ω, (1 + (Nat.choose (q + 2) 2 : ℚ)) :=
            sum_le_sum (fun ω _ => (div_le_div_iff_of_pos_right hrpos).mp (shoup_prime_ggm_bound (A ω)))
      _ = (Fintype.card Ω : ℚ) * (1 + (Nat.choose (q + 2) 2 : ℚ)) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
  rw [div_le_div_iff₀ (mul_pos hNpos hrpos) hrpos]; nlinarith

theorem gl_shoup_ggm_hardcore_barrier {r k n q_ext : ℕ} [Fact (Nat.Prime r)]
    (hrn : r ≤ 2 ^ n) (hk : 2 ≤ k)
    (P : ZMod r → Vec2 n → ZMod 2)
    (ext : Basis k n → PrimeGGMAlgo r q_ext)
    (hext : ∀ (x : ZMod r) (R : Basis k n),
      glRecoverScalar r (P x) R (trueInner (bitsOf r n x) R) = x → (ext R).solve x = x)
    {ε δ : ℚ} (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ ((univ.filter (fun x : ZMod r => ε ≤ predAdv (P x) (bitsOf r n x))).card : ℚ) /
      (r : ℚ)) :
    δ * (1 - (n : ℚ) / (4 * ((2 ^ k - 1 : ℕ) : ℚ) * ε ^ 2)) ≤
      (1 + (Nat.choose (q_ext + 2) 2 : ℚ)) / (r : ℚ) := by
  have hrpos_nat : 0 < r := (Fact.out : Nat.Prime r).pos
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hrpos_nat
  have hΩ : 0 < Fintype.card (Basis k n) := Fintype.card_pos
  set N : ℚ := (Fintype.card (Basis k n) : ℚ)
  have hNpos : (0 : ℚ) < N := Nat.cast_pos.mpr hΩ
  let GoodX := univ.filter (fun x : ZMod r => ε ≤ predAdv (P x) (bitsOf r n x))
  let SX (R : Basis k n) := univ.filter (fun x : ZMod r => (ext R).solve x = x)
  let SR (x : ZMod r) := univ.filter (fun R : Basis k n => (ext R).solve x = x)
  set α : ℚ := 1 - (n : ℚ) / (4 * ((2 ^ k - 1 : ℕ) : ℚ) * ε ^ 2)
  have hshoup : (∑ R : Basis k n, ((SX R).card : ℚ)) / (N * (r : ℚ)) ≤
      (1 + (Nat.choose (q_ext + 2) 2 : ℚ)) / (r : ℚ) := shoup_randomized_ggm_bound hΩ ext
  have hswap : ∑ R : Basis k n, ((SX R).card : ℚ) = ∑ x : ZMod r, ((SR x).card : ℚ) := by
    simp only [SX, SR, card_filter, Nat.cast_sum]; rw [sum_comm]
  by_cases hα : 0 ≤ α
  · have hlow : (GoodX.card : ℚ) / (r : ℚ) * α ≤
        (∑ R : Basis k n, ((SX R).card : ℚ)) / (N * (r : ℚ)) := by
      rw [hswap]
      have hinner : (GoodX.card : ℚ) * (N * α) ≤ ∑ x : ZMod r, ((SR x).card : ℚ) := by
        calc (GoodX.card : ℚ) * (N * α)
            = ∑ _x ∈ GoodX, N * α := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ GoodX, ((SR x).card : ℚ) := by
                refine sum_le_sum (fun x hx => ?_)
                have hgl := gl_scalar_recovery_bound hrpos_nat hrn hk (P x) x hε (mem_filter.mp hx).2
                have hsub : univ.filter (fun R : Basis k n =>
                    glRecoverScalar r (P x) R (trueInner (bitsOf r n x) R) = x) ⊆ SR x := fun R hR => by
                  simp only [SR, mem_filter, mem_univ, true_and] at hR ⊢; exact hext x R hR
                have hle : α ≤ ((SR x).card : ℚ) / N :=
                  le_trans hgl (div_le_div_of_nonneg_right
                    (Nat.cast_le.mpr (card_le_card hsub)) (le_of_lt hNpos))
                rwa [le_div_iff₀ hNpos, mul_comm] at hle
          _ ≤ ∑ x : ZMod r, ((SR x).card : ℚ) := sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
      rw [le_div_iff₀ (mul_pos hNpos hrpos)]
      have hrew : (GoodX.card : ℚ) / (r : ℚ) * α * (N * (r : ℚ)) = (GoodX.card : ℚ) * (N * α) := by
        field_simp [ne_of_gt hrpos]
      rw [hrew]; exact hinner
    exact le_trans (mul_le_mul_of_nonneg_right hδ hα) (le_trans hlow hshoup)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hδ0 (le_of_lt (lt_of_not_ge hα))) (by positivity)

theorem gl_shoup_delta_bound {r M n q_ext : ℕ} {ε δ : ℚ} (hδ0 : 0 ≤ δ)
    (hbar : δ * (1 - (n : ℚ) / (4 * (M : ℚ) * ε ^ 2)) ≤ (1 + (Nat.choose (q_ext + 2) 2 : ℚ)) / (r : ℚ))
    (hM : (n : ℚ) / (4 * (M : ℚ) * ε ^ 2) ≤ 1 / 2) :
    δ ≤ 2 * (1 + (Nat.choose (q_ext + 2) 2 : ℚ)) / (r : ℚ) := by
  have hmul : δ * (1 / 2 : ℚ) ≤ δ * (1 - (n : ℚ) / (4 * (M : ℚ) * ε ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ0
  have h2 : δ * (1 / 2 : ℚ) ≤ (1 + (Nat.choose (q_ext + 2) 2 : ℚ)) / (r : ℚ) := le_trans hmul hbar
  rw [mul_div_assoc]; linarith

theorem gl_shoup_query_lower_bound {r M n q_ext : ℕ} (hr : 0 < r) {ε δ : ℚ} (hδ0 : 0 ≤ δ)
    (hbar : δ * (1 - (n : ℚ) / (4 * (M : ℚ) * ε ^ 2)) ≤ (1 + (Nat.choose (q_ext + 2) 2 : ℚ)) / (r : ℚ))
    (hM : (n : ℚ) / (4 * (M : ℚ) * ε ^ 2) ≤ 1 / 2) :
    δ * (r : ℚ) / 2 ≤ 1 + ((q_ext + 2 : ℚ) * (q_ext + 1 : ℚ)) / 2 := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr
  have hdel := gl_shoup_delta_bound hδ0 hbar hM
  have hchoose : (Nat.choose (q_ext + 2) 2 : ℚ) = ((q_ext + 2 : ℚ) * (q_ext + 1 : ℚ)) / 2 := by
    have hnat : 2 * Nat.choose (q_ext + 2) 2 = (q_ext + 2) * (q_ext + 1) := by
      rw [Nat.choose_two_right]
      have hsub : q_ext + 2 - 1 = q_ext + 1 := by omega
      rw [hsub]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (q_ext + 2)).two_dvd
    have hq : (2 : ℚ) * (Nat.choose (q_ext + 2) 2 : ℚ) = (q_ext + 2 : ℚ) * (q_ext + 1 : ℚ) := by
      exact_mod_cast hnat
    linarith
  have hmul : δ * (r : ℚ) ≤ 2 * (1 + (Nat.choose (q_ext + 2) 2 : ℚ)) := by
    have h1 := mul_le_mul_of_nonneg_right hdel (le_of_lt hrpos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hrpos)] at h1
  rw [hchoose] at hmul; linarith

end GoldreichLevinECDLP
