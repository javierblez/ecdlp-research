import Mathlib.Tactic

namespace ECDLP.R377

/-- Unified Jacobi intersection addition S-coordinate on J_k: s^2 + c^2 = 1, k*s^2 + d^2 = 1. -/
def jacobiAddS {R : Type*} [CommRing R] (s1 c1 d1 s2 c2 d2 : R) : R :=
  s1 * c2 * d2 + s2 * c1 * d1

/-- Unified Jacobi intersection addition C-coordinate. -/
def jacobiAddC {R : Type*} [CommRing R] (s1 c1 d1 s2 c2 d2 : R) : R :=
  c1 * c2 - s1 * d1 * s2 * d2

/-- Unified Jacobi intersection addition D-coordinate. -/
def jacobiAddD {R : Type*} [CommRing R] (k s1 c1 d1 s2 c2 d2 : R) : R :=
  d1 * d2 - k * s1 * c1 * s2 * c2

/-- Unified Jacobi intersection addition homogeneous Z-denominator. -/
def jacobiAddZ {R : Type*} [CommRing R] (k s1 s2 : R) : R :=
  1 - k * s1 ^ 2 * s2 ^ 2

/-- Specialized Jacobi intersection doubling S-coordinate. -/
def jacobiDblS {R : Type*} [CommRing R] (s c d : R) : R :=
  2 * s * c * d

/-- Specialized Jacobi intersection doubling C-coordinate. -/
def jacobiDblC {R : Type*} [CommRing R] (k s : R) : R :=
  1 - 2 * s ^ 2 + k * s ^ 4

/-- Specialized Jacobi intersection doubling D-coordinate. -/
def jacobiDblD {R : Type*} [CommRing R] (k s : R) : R :=
  1 - 2 * k * s ^ 2 + k * s ^ 4

/-- Specialized Jacobi intersection doubling Z-coordinate. -/
def jacobiDblZ {R : Type*} [CommRing R] (k s : R) : R :=
  1 - k * s ^ 4

/-- Projective unified Jacobi intersection addition S-coordinate. -/
def jacobiProjAddS {R : Type*} [CommRing R] (S1 C1 D1 Z1 S2 C2 D2 Z2 : R) : R :=
  S1 * C2 * D2 * Z1 + S2 * C1 * D1 * Z2

/-- Projective unified Jacobi intersection addition C-coordinate. -/
def jacobiProjAddC {R : Type*} [CommRing R] (S1 C1 D1 Z1 S2 C2 D2 Z2 : R) : R :=
  C1 * C2 * Z1 * Z2 - S1 * D1 * S2 * D2

/-- Projective unified Jacobi intersection addition D-coordinate. -/
def jacobiProjAddD {R : Type*} [CommRing R] (k S1 C1 D1 Z1 S2 C2 D2 Z2 : R) : R :=
  D1 * D2 * Z1 * Z2 - k * S1 * C1 * S2 * C2

/-- Projective unified Jacobi intersection addition Z-coordinate. -/
def jacobiProjAddZ {R : Type*} [CommRing R] (k S1 Z1 S2 Z2 : R) : R :=
  Z1 ^ 2 * Z2 ^ 2 - k * S1 ^ 2 * S2 ^ 2

/-- Negation -(s, c, d) = (-s, c, d) preserves both defining quadrics of J_k. -/
theorem jacobi_neg_on_curve {R : Type*} [CommRing R] (k s c d : R)
    (hs1 : s ^ 2 + c ^ 2 = 1) (hs2 : k * s ^ 2 + d ^ 2 = 1) :
    (-s) ^ 2 + c ^ 2 = 1 ∧ k * (-s) ^ 2 + d ^ 2 = 1 := by
  constructor
  · linear_combination hs1
  · linear_combination hs2

/-- Identity element O = (0, 1, 1) acts as right and left neutral element for unified addition. -/
theorem jacobi_add_zero {R : Type*} [CommRing R] (k s c d : R) :
    (jacobiAddS s c d 0 1 1 = s ∧
     jacobiAddC s c d 0 1 1 = c ∧
     jacobiAddD k s c d 0 1 1 = d ∧
     jacobiAddZ k s 0 = 1) ∧
    (jacobiAddS 0 1 1 s c d = s ∧
     jacobiAddC 0 1 1 s c d = c ∧
     jacobiAddD k 0 1 1 s c d = d ∧
     jacobiAddZ k 0 s = 1) := by
  unfold jacobiAddS jacobiAddC jacobiAddD jacobiAddZ
  refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩

/-- Unified Jacobi intersection addition is coordinatewise commutative. -/
theorem jacobi_add_comm {R : Type*} [CommRing R] (k s1 c1 d1 s2 c2 d2 : R) :
    jacobiAddS s1 c1 d1 s2 c2 d2 = jacobiAddS s2 c2 d2 s1 c1 d1 ∧
    jacobiAddC s1 c1 d1 s2 c2 d2 = jacobiAddC s2 c2 d2 s1 c1 d1 ∧
    jacobiAddD k s1 c1 d1 s2 c2 d2 = jacobiAddD k s2 c2 d2 s1 c1 d1 ∧
    jacobiAddZ k s1 s2 = jacobiAddZ k s2 s1 := by
  unfold jacobiAddS jacobiAddC jacobiAddD jacobiAddZ
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Specializing unified addition to P + P yields the closed-form doubling coordinates. -/
theorem jacobi_doubling_formulas {R : Type*} [CommRing R] (k s c d : R)
    (hs1 : s ^ 2 + c ^ 2 = 1) (hs2 : k * s ^ 2 + d ^ 2 = 1) :
    jacobiAddS s c d s c d = jacobiDblS s c d ∧
    jacobiAddC s c d s c d = jacobiDblC k s ∧
    jacobiAddD k s c d s c d = jacobiDblD k s ∧
    jacobiAddZ k s s = jacobiDblZ k s := by
  unfold jacobiAddS jacobiAddC jacobiAddD jacobiAddZ
  unfold jacobiDblS jacobiDblC jacobiDblD jacobiDblZ
  refine ⟨by ring, ?_, ?_, by ring⟩
  · linear_combination hs1 - s ^ 2 * hs2
  · linear_combination hs2 - k * s ^ 2 * hs1

/-- Adding P = (s, c, d) and -P = (-s, c, d) yields (0, Z2, Z2, Z2) with Z2 = 1 - k*s^4. -/
theorem jacobi_negation_cancellation {R : Type*} [CommRing R] (k s c d : R)
    (hs1 : s ^ 2 + c ^ 2 = 1) (hs2 : k * s ^ 2 + d ^ 2 = 1) :
    jacobiAddS s c d (-s) c d = 0 ∧
    jacobiAddC s c d (-s) c d = jacobiDblZ k s ∧
    jacobiAddD k s c d (-s) c d = jacobiDblZ k s ∧
    jacobiAddZ k s (-s) = jacobiDblZ k s := by
  unfold jacobiAddS jacobiAddC jacobiAddD jacobiAddZ jacobiDblZ
  refine ⟨by ring, ?_, ?_, by ring⟩
  · linear_combination hs1 + s ^ 2 * hs2
  · linear_combination hs2 + k * s ^ 2 * hs1

/-- The doubled projective point (S2, C2, D2, Z2) satisfies both projective curve equations. -/
theorem jacobi_doubling_preserves_curve {R : Type*} [CommRing R] (k s c d : R)
    (hs1 : s ^ 2 + c ^ 2 = 1) (hs2 : k * s ^ 2 + d ^ 2 = 1) :
    (jacobiDblS s c d) ^ 2 + (jacobiDblC k s) ^ 2 = (jacobiDblZ k s) ^ 2 ∧
    k * (jacobiDblS s c d) ^ 2 + (jacobiDblD k s) ^ 2 = (jacobiDblZ k s) ^ 2 := by
  unfold jacobiDblS jacobiDblC jacobiDblD jacobiDblZ
  constructor
  · linear_combination 4 * s ^ 2 * d ^ 2 * hs1 + 4 * s ^ 2 * (1 - s ^ 2) * hs2
  · linear_combination 4 * k * s ^ 2 * d ^ 2 * hs1 + 4 * k * s ^ 2 * (1 - s ^ 2) * hs2

/-- Homogeneous projective doubling specialization, negation cancellation, and curve preservation. -/
theorem jacobi_proj_doubling_and_negation {R : Type*} [CommRing R] (k S C D Z : R)
    (h1 : S ^ 2 + C ^ 2 = Z ^ 2) (h2 : k * S ^ 2 + D ^ 2 = Z ^ 2) :
    (jacobiProjAddS S C D Z S C D Z = 2 * S * C * D * Z ∧
     jacobiProjAddC S C D Z S C D Z = Z ^ 4 - 2 * S ^ 2 * Z ^ 2 + k * S ^ 4 ∧
     jacobiProjAddD k S C D Z S C D Z = Z ^ 4 - 2 * k * S ^ 2 * Z ^ 2 + k * S ^ 4 ∧
     jacobiProjAddZ k S Z S Z = Z ^ 4 - k * S ^ 4) ∧
    (jacobiProjAddS S C D Z (-S) C D Z = 0 ∧
     jacobiProjAddC S C D Z (-S) C D Z = Z ^ 4 - k * S ^ 4 ∧
     jacobiProjAddD k S C D Z (-S) C D Z = Z ^ 4 - k * S ^ 4 ∧
     jacobiProjAddZ k S Z (-S) Z = Z ^ 4 - k * S ^ 4) ∧
    ((2 * S * C * D * Z) ^ 2 + (Z ^ 4 - 2 * S ^ 2 * Z ^ 2 + k * S ^ 4) ^ 2 =
       (Z ^ 4 - k * S ^ 4) ^ 2 ∧
     k * (2 * S * C * D * Z) ^ 2 + (Z ^ 4 - 2 * k * S ^ 2 * Z ^ 2 + k * S ^ 4) ^ 2 =
       (Z ^ 4 - k * S ^ 4) ^ 2) := by
  unfold jacobiProjAddS jacobiProjAddC jacobiProjAddD jacobiProjAddZ
  refine ⟨⟨by ring, ?_, ?_, by ring⟩, ⟨by ring, ?_, ?_, by ring⟩, ⟨?_, ?_⟩⟩
  · linear_combination Z ^ 2 * h1 - S ^ 2 * h2
  · linear_combination Z ^ 2 * h2 - k * S ^ 2 * h1
  · linear_combination Z ^ 2 * h1 + S ^ 2 * h2
  · linear_combination Z ^ 2 * h2 + k * S ^ 2 * h1
  · linear_combination 4 * S ^ 2 * D ^ 2 * Z ^ 2 * h1 + 4 * S ^ 2 * (Z ^ 2 - S ^ 2) * Z ^ 2 * h2
  · linear_combination
      4 * k * S ^ 2 * D ^ 2 * Z ^ 2 * h1 + 4 * k * S ^ 2 * (Z ^ 2 - S ^ 2) * Z ^ 2 * h2

/-- Target theorem ECDLP.R377.H2: Over any CommRing R, for P = (s, c, d) on the Jacobi
intersection curve J_k (s^2 + c^2 = 1, k*s^2 + d^2 = 1):
(1) Specializing unified addition to P + P gives
    S2 = 2*s*c*d, C2 = 1 - 2*s^2 + k*s^4, D2 = 1 - 2*k*s^2 + k*s^4, Z2 = 1 - k*s^4;
(2) Negation cancellation gives (s, c, d) + (-s, c, d) = (0, Z2, Z2, Z2);
(3) The doubled point satisfies S2^2 + C2^2 = Z2^2 and k*S2^2 + D2^2 = Z2^2. -/
theorem H2 {R : Type*} [CommRing R] (k s c d : R)
    (hs1 : s ^ 2 + c ^ 2 = 1) (hs2 : k * s ^ 2 + d ^ 2 = 1) :
    (jacobiAddS s c d s c d = 2 * s * c * d ∧
     jacobiAddC s c d s c d = 1 - 2 * s ^ 2 + k * s ^ 4 ∧
     jacobiAddD k s c d s c d = 1 - 2 * k * s ^ 2 + k * s ^ 4 ∧
     jacobiAddZ k s s = 1 - k * s ^ 4) ∧
    (jacobiAddS s c d (-s) c d = 0 ∧
     jacobiAddC s c d (-s) c d = 1 - k * s ^ 4 ∧
     jacobiAddD k s c d (-s) c d = 1 - k * s ^ 4 ∧
     jacobiAddZ k s (-s) = 1 - k * s ^ 4) ∧
    ((2 * s * c * d) ^ 2 + (1 - 2 * s ^ 2 + k * s ^ 4) ^ 2 = (1 - k * s ^ 4) ^ 2 ∧
     k * (2 * s * c * d) ^ 2 + (1 - 2 * k * s ^ 2 + k * s ^ 4) ^ 2 = (1 - k * s ^ 4) ^ 2) := by
  have hdbl := jacobi_doubling_formulas k s c d hs1 hs2
  have hneg := jacobi_negation_cancellation k s c d hs1 hs2
  have hcurv := jacobi_doubling_preserves_curve k s c d hs1 hs2
  exact ⟨hdbl, hneg, hcurv⟩

/-- Field-level affine corollary: when Z2 = 1 - k*s^4 != 0, (s, c, d) + (-s, c, d) projects
exactly to O = (0, 1, 1) and the affine doubled point lies on J_k. -/
theorem H2_field {K : Type*} [Field K] (k s c d : K)
    (hs1 : s ^ 2 + c ^ 2 = 1) (hs2 : k * s ^ 2 + d ^ 2 = 1)
    (hz : 1 - k * s ^ 4 ≠ 0) :
    (jacobiAddS s c d (-s) c d / jacobiAddZ k s (-s) = 0 ∧
     jacobiAddC s c d (-s) c d / jacobiAddZ k s (-s) = 1 ∧
     jacobiAddD k s c d (-s) c d / jacobiAddZ k s (-s) = 1) ∧
    ((jacobiDblS s c d / jacobiDblZ k s) ^ 2 + (jacobiDblC k s / jacobiDblZ k s) ^ 2 = 1 ∧
     k * (jacobiDblS s c d / jacobiDblZ k s) ^ 2 + (jacobiDblD k s / jacobiDblZ k s) ^ 2 = 1) := by
  have hneg := jacobi_negation_cancellation k s c d hs1 hs2
  have hcurv := jacobi_doubling_preserves_curve k s c d hs1 hs2
  have hz' : jacobiDblZ k s ≠ 0 := hz
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hneg.1, hneg.2.2.2]
    exact zero_div _
  · rw [hneg.2.1, hneg.2.2.2]
    exact div_self hz'
  · rw [hneg.2.2.1, hneg.2.2.2]
    exact div_self hz'
  · field_simp [hz']
    exact hcurv.1
  · field_simp [hz']
    exact hcurv.2

end ECDLP.R377
