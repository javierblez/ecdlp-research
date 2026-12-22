import Mathlib.Tactic

/-!
# Arikan Polar Codes, Butterfly Transform, Bhattacharyya, Matsui, and Carter-Wegman

Five coding-theory, cryptography, and information-theory theorems:
1. Arikan BEC polarization conservation and ordering Z^+ <= Z <= Z^-.
2. Arikan G_2 and G_4 butterfly matrices are involutions over ZMod 2.
3. Bhattacharyya coefficient bound BC^2 <= 1 and exact Hellinger identity.
4. Matsui piling-up lemma for XOR bias of independent binary variables.
5. Carter-Wegman 2-universal affine hash exact pairwise bijection over any field.
-/

namespace ArikanPolarButterflyBhattacharyyaMatsui

/-- Arikan BEC channel-combine/split conservation and polarization ordering. -/
theorem arikan_polar_bhattacharyya {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : K) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    let zm := 2 * z - z ^ 2
    let zp := z ^ 2
    zm + zp = 2 * z ∧
    0 ≤ zp ∧ zp ≤ z ∧ z ≤ zm ∧ zm ≤ 1 := by
  dsimp only
  refine ⟨by ring, sq_nonneg z, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- Arikan polar kernel G_2 and Kronecker square G_4 are involutions over ZMod 2. -/
def G2 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![1, 0;
     1, 1]

def G4 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![1, 0, 0, 0;
     1, 1, 0, 0;
     1, 0, 1, 0;
     1, 1, 1, 1]

theorem arikan_butterfly_involutions :
    G2 * G2 = 1 ∧ G4 * G4 = 1 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [G2, Matrix.mul_apply, Fin.sum_univ_two] <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [G4, Matrix.mul_apply, Fin.sum_univ_four] <;> decide

/-- Binary Bhattacharyya coefficient satisfies BC^2 <= 1 and 1 - BC = H^2. -/
theorem bhattacharyya_hellinger_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sp s1p sq s1q : K) (hp : sp ^ 2 + s1p ^ 2 = 1) (hq : sq ^ 2 + s1q ^ 2 = 1) :
    let bc := sp * sq + s1p * s1q
    bc ^ 2 ≤ 1 ∧ 1 - bc = ((sp - sq) ^ 2 + (s1p - s1q) ^ 2) / 2 := by
  dsimp only
  constructor
  · have hlag : (sp * sq + s1p * s1q) ^ 2 + (sp * s1q - s1p * sq) ^ 2 =
        (sp ^ 2 + s1p ^ 2) * (sq ^ 2 + s1q ^ 2) := by ring
    rw [hp, hq, one_mul] at hlag
    nlinarith [sq_nonneg (sp * s1q - s1p * sq)]
  · linear_combination -(hp + hq) / 2

/-- Matsui's piling-up lemma: XOR bias satisfies p_xor - 1/2 = 2^(n-1) * prod(eps_i). -/
def xorProb {K : Type*} [Field K] [CharZero K] : List K → K
  | [] => 1
  | e :: es => (1 / 2 + e) * xorProb es + (1 / 2 - e) * (1 - xorProb es)

theorem matsui_piling_up_step {K : Type*} [Field K] [CharZero K]
    (e1 e2 : K) :
    (1 / 2 + e1) * (1 / 2 + e2) + (1 / 2 - e1) * (1 / 2 - e2) = 1 / 2 + 2 * e1 * e2 := by
  ring

theorem matsui_piling_up_lemma {K : Type*} [Field K] [CharZero K] (e0 : K) (es : List K) :
    xorProb (e0 :: es) - 1 / 2 =
      (2 : K) ^ es.length * e0 * es.prod := by
  induction es generalizing e0 with
  | nil =>
    simp [xorProb]
  | cons e1 rest ih =>
    have hrec : xorProb (e0 :: e1 :: rest) =
        1 / 2 + 2 * e0 * (xorProb (e1 :: rest) - 1 / 2) := by
      simp only [xorProb]
      ring
    rw [hrec, ih e1]
    simp only [List.length_cons, List.prod_cons, pow_succ]
    ring

/-- Carter-Wegman affine hash family h_{a,b}(x) = a*x + b is strictly 2-universal over any field. -/
theorem carter_wegman_2universal_bijection {K : Type*} [Field K]
    (x1 x2 y1 y2 : K) (hne : x1 ≠ x2) :
    ∃! ab : K × K, ab.1 * x1 + ab.2 = y1 ∧ ab.1 * x2 + ab.2 = y2 := by
  have hdx : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨((y1 - y2) / (x1 - x2), y1 - (y1 - y2) / (x1 - x2) * x1), ?_, ?_⟩
  · constructor
    · ring
    · field_simp [hdx]
      ring
  · rintro ⟨a, b⟩ ⟨h1, h2⟩
    have ha : a = (y1 - y2) / (x1 - x2) := by
      apply (eq_div_iff hdx).mpr
      linear_combination h1 - h2
    have hb : b = y1 - (y1 - y2) / (x1 - x2) * x1 := by
      rw [← ha]
      linear_combination h1
    exact Prod.ext ha hb

end ArikanPolarButterflyBhattacharyyaMatsui
