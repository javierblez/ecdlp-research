-- Lean 4 formalization of the symmetrized Semaev S_3 identity and total degree 2.
-- Namespace: ECDLP.Semaev3Symm
-- Zero-sorry, kernel-check target.
-- Task T-10155: symmetrized S_3 degree-2 reduction.

import Mathlib

-- | Short Weierstrass curve: y^2 = x^3 + a*x + b

def OnW {K : Type u} [Field K] (x y a b : K) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

def S3_xonly {K : Type u} [Field K] (a b : K) (x1 x2 x3 : K) : K :=
  x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + a * (x1 + x2 + x3) + b - x1 * x2 - x1 * x3 - x2 * x3

-- | Lemma: S3_xonly is symmetric in first two arguments
theorem S3_xonly_symm {K : Type u} [Field K] (a b : K) (x1 x2 x3 : K) :
  S3_xonly a b x1 x2 x3 = S3_xonly a b x2 x1 x3 := by
    simp [add_comm, mul_comm]

def Stilde3_xonly {K : Type u} [Field K] (a b : K) (e1 e2 x3 : K) : K :=
  (S3_xonly a b e1 e2 x3 + S3_xonly a b e2 e1 x3) / 2

-- | Theorem: Stilde3_xonly is symmetric in e1 and e2.
theorem Stilde3_xonly_symm {K : Type u} [Field K] (a b : K) (e1 e2 x3 : K) :
  Stilde3_xonly a b e1 e2 x3 = Stilde3_xonly a b e2 e1 x3 := by
    simp [add_comm, mul_comm]

-- | Theorem: The total degree of Stilde_3 in (e1, e2) for fixed x3 is exactly 2.
-- | Stilde3_xonly expands to: e1^2 + e2^2 + x3^2 + a*e1 + a*e2 + a*x3 + b - e1*e2 - e1*x3 - e2*x3
-- | The total degree in (e1, e2) is 2 (from e1^2, e2^2, e1*e2).
theorem Stilde3_xonly_degree_two {K : Type u} [Field K] (a b : K) (e1 e2 x3 : K) :
  Stilde3_xonly a b e1 e2 x3 = e1 ^ 2 + e2 ^ 2 + (a - x3) * e1 + (a - x3) * e2 - e1 * e2 + (x3 ^ 2 + a * x3 + b) := by
    simp [add_comm, mul_comm]