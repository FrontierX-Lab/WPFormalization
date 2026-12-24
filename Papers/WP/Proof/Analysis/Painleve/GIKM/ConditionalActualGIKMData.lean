import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualNumericalStokes
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCoefficientContour

/-! A faithful conditional realization of every original GIKM field on the
same actual family. The sole input is the still unproved numerical value of
the actual Borel connection coefficient. No existence root is replaced. -/
noncomputable section
namespace WP.Analysis.PainleveConditionalGIKM
open PainleveCCHActual PainleveGIKMActual PainleveOrderedJumpActual PainleveContourActual
open WP.External.PainleveAnalytic WP.HigherOrder

/-- Conditional assembly, retaining the exact numerical obligation as an
explicit mathematical input rather than assuming any analytic GIKM field. -/
def conditionalActualGIKMData
    (hS : actualCCHLocalS = -((Real.sqrt (6 / 5) / (2 * Real.pi) : ℝ) : ℂ)) :
    GIKMData where
  u := family
  a := zeroInstantonCoefficient
  a_zero := zeroInstantonCoefficient_zero
  a_recursion := zeroInstantonCoefficient_recursion
  b := actualSymbolicBCoefficient
  b_zero := actualSymbolicBCoefficient_zero
  b_recursion := actualSymbolicBCoefficient_recursion
  periodic := family_periodic
  rotation := family_rotation
  sector_analytic := family_sector_analytic
  ode := family_ode
  fixed_algebraic := family_fixed_algebraic
  fixed_leading_jump := by
    simpa only [actual_numerical_stokes_iff.mp hS,
      show PainleveNativeActual.action = WP.External.PainleveAnalytic.action from rfl]
      using ordered_family_leading_symbolic
  fixed_order_jump := by
    intro m
    simpa only [actual_numerical_stokes_iff.mp hS,
      show PainleveNativeActual.action = WP.External.PainleveAnalytic.action from rfl]
      using ordered_family_fixed_order_symbolic m
  contour_radius := actualContourRadius
  contour_radius_pos := actual_contour_radius_pos
  coefficient_contour := actual_coefficient_contour

theorem conditional_nonempty_gikm_data
    (hS : actualCCHLocalS = -((Real.sqrt (6 / 5) / (2 * Real.pi) : ℝ) : ℂ)) :
    Nonempty GIKMData := ⟨conditionalActualGIKMData hS⟩

lemma conditional_family
    (hS : actualCCHLocalS = -((Real.sqrt (6 / 5) / (2 * Real.pi) : ℝ) : ℂ)) :
    (conditionalActualGIKMData hS).u = family := rfl

lemma conditional_coefficient
    (hS : actualCCHLocalS = -((Real.sqrt (6 / 5) / (2 * Real.pi) : ℝ) : ℂ)) :
    (conditionalActualGIKMData hS).a = zeroInstantonCoefficient := rfl

lemma conditional_jump_coefficient
    (hS : actualCCHLocalS = -((Real.sqrt (6 / 5) / (2 * Real.pi) : ℝ) : ℂ)) :
    (conditionalActualGIKMData hS).b = actualSymbolicBCoefficient := rfl

lemma conditional_radius
    (hS : actualCCHLocalS = -((Real.sqrt (6 / 5) / (2 * Real.pi) : ℝ) : ℂ)) :
    (conditionalActualGIKMData hS).contour_radius = actualContourRadius := rfl

end WP.Analysis.PainleveConditionalGIKM
