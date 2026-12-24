import Papers.WP.Proof.Local.TupleIntegral.SamplingLaws
import Papers.WP.Proof.Local.TupleIntegral.PolishAndCap
import Papers.WP.Proof.Local.FiniteFactorial.Expectation

/-! Actual WP configurations inherit the proved universal geometric cap.
In particular, expected factorial masses and all bounded Borel integrals are
finite; none of these statistical statements is an interface field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.TupleIntegral
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External WP.External.HyperbolicPacking

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} Ppsi}
  {H : HyperbolicCurveGeometry.{0,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

theorem surfaceConfigurationLaw_ae_cap (B : SourceBundle A hcomplete)
    (S : PrimitiveSamplingMeasurability B) (R : ℝ) (M : ℕ)
    (hM : ∀ (Gamma : SurfaceGroup) (fr : FrameBundle Gamma),
      (frameConfiguration Gamma R fr).atoms.card ≤ M) (Gamma : CofiniteSurfaceGroup) :
    ∀ᵐ q ∂surfaceConfigurationLaw Gamma R, q.atoms.card ≤ M := by
  apply (ae_map_iff (S.frame Gamma.val R).aemeasurable
    (measurableSet_configuration_cap M)).2
  exact ae_of_all _ (hM Gamma.val)

theorem wpConfigurationLaw_ae_cap (B : SourceBundle A hcomplete)
    (S : PrimitiveSamplingMeasurability B) (g n : ℕ) (hs : WP.Stable g n)
    (R : ℝ) (M : ℕ)
    (hM : ∀ (Gamma : SurfaceGroup) (fr : FrameBundle Gamma),
      (frameConfiguration Gamma R fr).atoms.card ≤ M) :
    ∀ᵐ q ∂wpConfigurationLaw B g n hs R, q.atoms.card ≤ M := by
  rw [ae_iff, wpConfigurationLaw]
  change ((wpProbability G g n).bind
    (fun X => surfaceConfigurationLaw (B.cofiniteGroup g n hs X) R))
    {q : Configuration PSL2 | q.atoms.card ≤ M}ᶜ = 0
  rw [
    Measure.bind_apply (measurableSet_configuration_cap M).compl
      (S.family g n hs R).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact ae_of_all _ fun X => ae_iff.mp (surfaceConfigurationLaw_ae_cap B S R M hM _)

/-- The SAME cap is uniform in genus, cusp number, and source surface. -/
theorem wpConfigurationLaw_uniform_cap (B : SourceBundle A hcomplete)
    (S : PrimitiveSamplingMeasurability B) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℕ, ∀ g n (hs : WP.Stable g n),
      ∀ᵐ q ∂wpConfigurationLaw B g n hs R, q.atoms.card ≤ M := by
  obtain ⟨M, hM⟩ := frameConfiguration_uniform_cap R hR
  exact ⟨M, fun g n hs => wpConfigurationLaw_ae_cap B S g n hs R M hM⟩

theorem prelimitFactorialMeasure_finite (B : SourceBundle A hcomplete)
    (S : PrimitiveSamplingMeasurability B) (g n : ℕ) (hs : WP.Stable g n)
    (R : ℝ) (hR : 0 ≤ R) (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) (j : ℕ) :
    IsFiniteMeasure (prelimitFactorialMeasure B g n hs R j) := by
  let := wpConfigurationLaw_isProbability B S g n hs R hpos
  obtain ⟨M, hM⟩ := wpConfigurationLaw_uniform_cap B S R hR
  exact ExpectedProof.expectedFactorialMeasure_finite _ M (hM g n hs) j

/-- A single radius-dependent factorial-mass bound for the actual family,
uniform in both topological parameters. -/
theorem prelimitFactorialMeasure_uniform_mass (B : SourceBundle A hcomplete)
    (S : PrimitiveSamplingMeasurability B) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℕ, ∀ g n (hs : WP.Stable g n),
      G.wpMeasure g n (fun _ => 0) univ ≠ 0 → ∀ j : ℕ,
        prelimitFactorialMeasure B g n hs R j univ ≤ (M.descFactorial j : ℝ≥0∞) := by
  obtain ⟨M, hM⟩ := wpConfigurationLaw_uniform_cap B S R hR
  refine ⟨M, ?_⟩
  intro g n hs hpos j
  let := wpConfigurationLaw_isProbability B S g n hs R hpos
  exact ExpectedProof.expectedFactorialMeasure_univ_le _ M (hM g n hs) j

theorem prelimitFactorialMeasure_univ_eq_fallingMoment (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) (R : ℝ) (j : ℕ) :
    prelimitFactorialMeasure B g n hs R j univ =
      ∫⁻ q : Configuration PSL2, (q.atoms.card.descFactorial j : ℝ≥0∞)
        ∂wpConfigurationLaw B g n hs R := by
  rw [prelimitFactorialMeasure, expectedFactorialMeasure,
    Measure.bind_apply MeasurableSet.univ
      (ExpectedProof.measurable_orderedFactorialMeasure j).aemeasurable]
  simp_rw [InversionProof.orderedFactorialMeasure_univ]

theorem integrable_prelimitFactorialMeasure (B : SourceBundle A hcomplete)
    (S : PrimitiveSamplingMeasurability B) (g n : ℕ) (hs : WP.Stable g n)
    (R : ℝ) (hR : 0 ≤ R) (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a, ‖f a‖ ≤ C) :
    Integrable f (prelimitFactorialMeasure B g n hs R j) := by
  let := prelimitFactorialMeasure_finite B S g n hs R hR hpos j
  exact Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable C
    (ae_of_all _ hC)

end WP.V5.Local.TupleIntegral
