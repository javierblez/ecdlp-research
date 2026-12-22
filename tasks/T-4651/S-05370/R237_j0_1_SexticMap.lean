import Mathlib.Tactic

namespace J0SexticTwistCurve

theorem j0_sextic_twist_map {R : Type*} [CommRing R]
    (w xi b x' y' : R) (hw : w ^ 6 = xi) (hon : y' ^ 2 * xi = x' ^ 3 * xi + b) :
    (w ^ 3 * y') ^ 2 = (w ^ 2 * x') ^ 3 + b := by
  calc
    (w ^ 3 * y') ^ 2 = y' ^ 2 * w ^ 6 := by ring
    _ = y' ^ 2 * xi := by rw [hw]
    _ = x' ^ 3 * xi + b := hon
    _ = x' ^ 3 * w ^ 6 + b := by rw [hw]
    _ = (w ^ 2 * x') ^ 3 + b := by ring

end J0SexticTwistCurve
