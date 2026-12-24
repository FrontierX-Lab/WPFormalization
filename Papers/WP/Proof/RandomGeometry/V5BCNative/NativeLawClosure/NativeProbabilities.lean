import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeLawClosure.NativeRN

/-! Ordinary-child normalization reuses the existing independent BC finite
probability theorem. Native root/normalizer facts remain OWN deductions. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.NativeLawClosure
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot StarFactor OrdinaryOffspring CutRootComparison

theorem ordinaryChildLaw_probability : IsProbabilityMeasure ordinaryChildLaw :=
  (finite_and_critical_probability (Real.pi/2)
    (by constructor <;> linarith [Real.pi_pos]) 1 (by omega)).2.2

theorem native_finiteForestLaw_probability : IsProbabilityMeasure finiteForestLaw := by
  letI := ordinaryChildLaw_probability
  exact finiteForestLaw_probability NativeQ.raw_biased_mass_ne_zero native_biased_mass_ne_top

theorem native_finiteCompleteLaw_probability (n : ℕ) (hn : 2≤n) :
    IsProbabilityMeasure (finiteCompleteLaw n) := by
  letI := ordinaryChildLaw_probability
  exact NativeQ.finiteCompleteLaw_probability_of_finite n hn native_biased_mass_ne_top

theorem native_infiniteCompleteDecorationLaw_probability :
    IsProbabilityMeasure infiniteCompleteDecorationLaw := by
  letI := ordinaryChildLaw_probability
  exact NativeQ.infiniteCompleteLaw_probability_of_finite native_biased_mass_ne_top native_expectedChildren_ne_top

theorem native_sizeBiasedRootQ_probability : IsProbabilityMeasure sizeBiasedRootQ :=
  sizeBiasedRootQ_probability (ne_of_gt native_expectedChildren_pos) native_expectedChildren_ne_top

theorem native_root_likelihood_integral_add_cemetery (n : ℕ) (hn : 2≤n) :
    (∫⁻ d, rootLikelihood n d ∂infiniteCompleteDecorationLaw)+rootCemeteryMass n=1 := by
  letI := ordinaryChildLaw_probability
  exact NativeQ.root_likelihood_integral_add_cemetery n hn native_biased_mass_ne_top native_expectedChildren_ne_top

end WP.V5.Brownian.BC.NativeLawClosure
