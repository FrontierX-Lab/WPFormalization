import Papers.WP.Proof.Local.SamplingFamily.Law
import Papers.WP.Proof.Local.FiniteFactorial.FactorialKernel
import Papers.WP.Proof.Local.UniversalCyclicModels.ModelFibres

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.AnnularBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.FixedTuple
open WP.V5.Stage1.CyclicUnfold
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof WP.V5.Local.Factorial.ExpectedProof

def configurationTupleNN (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (q : Configuration PSL2) : ℝ≥0∞ := ∫⁻ a,f a ∂orderedFactorialMeasure q j

theorem measurable_configurationTupleNN (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (hf : Measurable f) : Measurable (configurationTupleNN j f) :=
  (Measure.measurable_lintegral hf).comp (ExpectedProof.measurable_orderedFactorialMeasure j)

theorem tupleSum_univ_eq_configurationNN (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (x : PSL2) :
    tupleSum Gamma R j univ f x=configurationTupleNN j f (framedConfiguration Gamma R x) := by
  rw [tupleSum_eq_finite,configurationTupleNN,orderedFactorialMeasure,lintegral_finsetSum_measure]
  simp only [lintegral_dirac,mem_univ,ite_true]

def fullNNFibre (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (Gamma : SurfaceGroup) : ℝ≥0∞ :=
  ∫⁻ fr,quotientTupleSum Gamma R j univ (univ_tuple_invariant _ j) f fr ∂frameMeasure Gamma

theorem fullNNFibre_eq_coordinate (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (hf : Measurable f) (Gamma : SurfaceGroup) :
    fullNNFibre R j f Gamma=
      ∫⁻ p : ℍ × ℝ, (dirichletDomain Gamma ×ˢ univ).indicator
        (fun p => configurationTupleNN j f (framedConfiguration Gamma R (modelFrame p))) p
        ∂((volume : Measure ℍ).prod rotationAngleLaw) := by
  let _ := rotationAngleLaw_isProbability
  rw [fullNNFibre,frameMeasure,lintegral_map
    (measurable_quotientTupleSum Gamma R j univ (univ_tuple_invariant _ j) f hf)
    ((continuous_frameProjection Gamma).comp continuous_modelFrame).measurable]
  change (∫⁻ p : ℍ × ℝ,tupleSum Gamma R j univ f (modelFrame p) ∂frameCoordinateMeasure Gamma)=_
  simp_rw [tupleSum_univ_eq_configurationNN]
  rw [frameCoordinateMeasure,Measure.restrict_prod_eq_prod_univ,
    lintegral_indicator ((measurable_dirichletDomain Gamma).prod MeasurableSet.univ)]

/-- Joint counting and the ORIGINAL Dirichlet-coordinate measure make the
FULL unnormalized nonnegative quotient fibre Borel on ALL surface groups.
No finite-coarea or field giving parametric quotient measures is required. -/
theorem measurable_fullNNFibre (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (hf : Measurable f) : Measurable (fullNNFibre R j f) := by
  let _ := rotationAngleLaw_isProbability
  have hm := (measurable_configurationTupleNN j f hf).comp
    (SamplingFamily.measurable_coordinateConfiguration R)
  have hi := hm.indicator SamplingFamily.measurableSet_coordinateDirichlet
  have hInt := hi.lintegral_prod_right' (ν := (volume : Measure ℍ).prod rotationAngleLaw)
  convert hInt using 1
  funext Gamma
  rw [fullNNFibre_eq_coordinate R j f hf Gamma]
  apply lintegral_congr
  intro p
  by_cases hp : p.1∈dirichletDomain Gamma
  · simp [Set.indicator,hp]
  · simp [Set.indicator,hp]

end WP.V5.Local.AnnularBorel
