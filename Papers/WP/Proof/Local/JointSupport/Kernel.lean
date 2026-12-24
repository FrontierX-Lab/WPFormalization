import Papers.WP.Proof.Local.WordLines.FullBorel
import Papers.WP.Proof.Local.SamplingFamily.Law
import Papers.WP.Proof.Local.SamplingCounting.FiniteKernel
import Papers.WP.Proof.Local.FiniteFactorial.FactorialKernel

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace WP.V5.Local.JointSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.Factorial.ExpectedProof WP.V5.Local.Factorial.InversionProof
open WP.V5.Local.WordLines WP.V5.Local.SamplingCounting

/-- The EXISTING literal ordered injective factorial measure, as a genuine
measurable kernel. No alternate tuple counting measure is introduced. -/
def factorialKernel (j : ℕ) : Kernel (Configuration PSL2) (Fin j → PSL2) where
  toFun q := orderedFactorialMeasure q j
  measurable' := WP.V5.Local.Factorial.ExpectedProof.measurable_orderedFactorialMeasure j

instance factorialKernel_sfinite (j : ℕ) : IsSFiniteKernel (factorialKernel j) := by
  apply isSFiniteKernel_of_pointwiseFinite
  intro q
  change IsFiniteMeasure (orderedFactorialMeasure q j)
  infer_instance

end WP.V5.Local.JointSupport
