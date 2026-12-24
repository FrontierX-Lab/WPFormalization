import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWindowOriginal

/-! Fourth logarithmic moment at every genus at least four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

theorem bare_three (i : ℕ) : P.psi i [3] = 0 := by
  apply P.vanish
  right
  right
  norm_num
  omega

theorem zero_four (i : ℕ) : P.psi i [0, 4] = 0 := by
  apply P.vanish
  right
  right
  norm_num
  omega

theorem one_three (i : ℕ) : P.psi i [1, 3] = 0 := by
  apply P.vanish
  right
  right
  norm_num
  omega

theorem zero_two_three (i : ℕ) : P.psi i [0, 2, 3] = 0 := by
  apply P.vanish
  right
  right
  norm_num
  omega

theorem zero_two_two_two (i : ℕ) : P.psi i [0, 2, 2, 2] = 0 := by
  apply P.vanish
  right
  right
  norm_num
  omega

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
