import Papers.WP.Proof.Local.ActualJointPlanarFamily.FullWindows
import Papers.WP.Proof.Local.FiniteFactorial.ZeroOrder

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
namespace WP.V5.Local.JointPrintedFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral

/-- The original zeroth factorial measure of every actual primitive process
is the unit mass at the literal empty tuple, independently of the radius. -/
theorem actual_zero_factorial_measure (eta : Measure SurfaceGroup)
    [IsProbabilityMeasure eta] (R : ℝ) :
    expectedFactorialMeasure (eta.map (fun Gamma => primitiveConfigurationExact Gamma R)) 0 =
      Measure.dirac (fun i : Fin 0 => Fin.elim0 i) := by
  let : IsProbabilityMeasure (eta.map (fun Gamma => primitiveConfigurationExact Gamma R)) :=
    (Measure.isProbabilityMeasure_map_iff
      (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact R).aemeasurable).mpr inferInstance
  exact ZeroOrder.expectedFactorialMeasure_zero_of_probability _

/-- The j=0 original test is evaluated at the empty tuple; no positive-order
printed density or new reference functional is invented for it. -/
theorem actual_zero_factorial_integral (eta : Measure SurfaceGroup)
    [IsProbabilityMeasure eta] (R : ℝ) (f : (Fin 0 → PSL2) → ℝ) :
    (∫a, f a ∂expectedFactorialMeasure
      (eta.map (fun Gamma => primitiveConfigurationExact Gamma R)) 0) =
      f (fun i : Fin 0 => Fin.elim0 i) := by
  rw [actual_zero_factorial_measure, integral_dirac]

end WP.V5.Local.JointPrintedFamily
