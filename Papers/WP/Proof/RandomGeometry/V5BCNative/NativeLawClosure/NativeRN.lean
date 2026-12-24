import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.All

/-! Instantiate the actual RN formula using the native q mass and first moment
obtained from the original angular-cell bound. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.NativeLawClosure
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot StarFactor OrdinaryOffspring CutRootComparison

theorem native_biased_mass_ne_top : biasedRootPatchMeasure univ ≠ ∞ :=
  actual_biased_root_finite_of_cutRoot cutRootMeasure_finite_from_angular_decay

theorem native_expectedChildren_pos : 0<expectedChildren :=
  NativeQ.expectedChildren_pos_of_finite native_biased_mass_ne_top

theorem native_rootNormalizer_pos (n : ℕ) (hn : 2≤n) : 0<rootNormalizer n :=
  NativeQ.rootNormalizer_pos n hn native_biased_mass_ne_top

theorem native_full_root_RN (n : ℕ) :
    finiteCompleteLaw n =
      (infiniteCompleteDecorationLaw.withDensity (rootLikelihood n)).map Sum.inr +
        rootCemeteryMass n • Measure.dirac (Sum.inl ()) :=
  NativeQ.full_root_RN_of_finite n native_biased_mass_ne_top native_expectedChildren_ne_top

end WP.V5.Brownian.BC.NativeLawClosure
