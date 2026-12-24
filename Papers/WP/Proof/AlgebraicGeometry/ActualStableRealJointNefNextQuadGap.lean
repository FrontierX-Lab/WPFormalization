import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourTwosValue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextQuadMoment

/-! Fourth logarithmic moment at every genus at least four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

variable (g : ℕ)
local notation "r" => ((3 * g - 6 : ℕ) : ℤ)
local notation "T" => PsiTheory.psi P g [((3 * g - 2 : ℕ) : ℤ)]

set_option maxHeartbeats 600000 in
-- Substitute the five entries of the fourth logarithmic moment.
theorem fourth_value (hg : 4 ≤ g) :
    mixedJ P g (3 * g - 6) =
      (336875 - 8675460 * (g : ℝ) + 31312837 * g ^ 2 - 85794348 * g ^ 3 +
        152441376 * g ^ 4 - 171735840 * g ^ 5 + 128418048 * g ^ 6 -
        57480192 * g ^ 7 + 11176704 * g ^ 8) / 336875 * T := by
  rw [moment_four P g hg, tau_four_twos P g hg, tau_two_two_three P g hg,
    tau_three_three P g hg, tau_two_four P g hg, tau_five P g hg]
  ring

def fourthDiscriminant (x : ℝ) :=
  (2305911100254300 + 7177119569587887 * x + 10145123055351490 * x ^ 2 +
    8599956451392663 * x ^ 3 + 4859207631063500 * x ^ 4 + 1922110152374976 * x ^ 5 +
    543270736238400 * x ^ 6 + 109741709588544 * x ^ 7 + 15529170700800 * x ^ 8 +
    1466294752512 * x ^ 9 + 83154677760 * x ^ 10 + 2145927168 * x ^ 11) / 58953125

set_option maxHeartbeats 1400000 in
-- The discriminant has degree eleven and positive coefficients about genus four.
theorem fourth_gap (hg : 4 ≤ g) :
    mixedJ P g (3 * g - 5) ^ 2 - mixedJ P g (3 * g - 6) * mixedJ P g (3 * g - 4) =
      fourthDiscriminant ((g : ℝ) - 4) * T ^ 2 := by
  rw [fourth_value P g hg, moment_three P g (by omega), moment_two P g (by omega),
    tau_two_two_two P g (by omega), tau_two_three P g (by omega), tau_four P g (by omega),
    tau_two_two P g (by omega), tau_three P g (by omega), fourthDiscriminant]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
