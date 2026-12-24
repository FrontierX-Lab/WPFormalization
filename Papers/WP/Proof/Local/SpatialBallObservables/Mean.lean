import Papers.WP.Proof.Local.Targets.MeasuredQuotients
import Papers.WP.Proof.Local.SpatialBallObservables.Bounds
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Papers.WP.Proof.Local.FiniteFactorial.EventTV

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe v w
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane NNReal ENNReal ProbabilityTheory
namespace WP.V5.Local.SpatialBall
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.AreaRootedBalls WP.V5.MeasuredGeometry WP.External WP.External.HyperbolicPacking
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}

/-- A bind-form instance of Mathlib's kernel integral_comp. -/
theorem integral_probability_bind {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (κ : Kernel Ω E) [IsMarkovKernel κ]
    (F : E → ℝ) (hF : Measurable F) (M : ℝ) (hbound : ∀ b, |F b| ≤ M) :
    ∫ b, F b ∂μ.bind κ = ∫ X, ∫ b, F b ∂κ X ∂μ := by
  have hi : Integrable F ((κ ∘ₖ Kernel.const Unit μ) ()) :=
    Integrable.of_bound hF.stronglyMeasurable.aestronglyMeasurable M
      (ae_of_all _ fun b => by simpa only [Real.norm_eq_abs] using hbound b)
  exact ProbabilityTheory.Kernel.integral_comp hi

theorem wp_mean_spatialAverage (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0)
    (F : CompactGHP → ℝ) (hF : Measurable F) (M : ℝ) (hbound : ∀ b, |F b| ≤ M) :
    ∫ X, spatialAverage B C g n hs X r F ∂wpProbability G g n =
      ∫ b, F b ∂wpBallLaw B C g n hs r := by
  let := wpProbability_isProbabilityMeasure G g n hs hpos
  simp_rw [spatialAverage_eq_ball_integral B C g n hs _ r F hF]
  exact (integral_probability_bind (wpProbability G g n)
    (sourceBallKernel B C g n hs r) F hF M hbound).symm

/-- The finite-WP first moment error is controlled by the literal event-sup
TV convention used in the paper. This does not assume or prove convergence. -/
theorem wp_mean_error_le_two_mul_tv (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0)
    (ν : Measure CompactGHP) [IsProbabilityMeasure ν]
    (F : CompactGHP → ℝ) (hF : Measurable F) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ b, |F b| ≤ M) :
    |(∫ X, spatialAverage B C g n hs X r F ∂wpProbability G g n) - ∫ b, F b ∂ν| ≤
      (2*M) * WP.V5.Local.Factorial.totalVariationDistance (wpBallLaw B C g n hs r) ν := by
  rw [wp_mean_spatialAverage B C g n hs r hpos F hF M hbound]
  have : IsProbabilityMeasure (wpBallLaw B C g n hs r) := by
    rw [wpBallLaw_eq_rooted_surface_pushforward]
    let := WP.V5.Local.SurfaceRooting.surfaceRootedWPLaw_isProbability B g n hs hpos
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_quotientBall C r).aemeasurable).mpr inferInstance
  exact WP.V5.Local.Factorial.TVProof.abs_integral_sub_le_two_mul_tv _ _ F hF M hM hbound

/-- Comparison with a given unframed hyperbolic law uses only the approved
Borel class projection; no measurable choice of representatives is asserted. -/
theorem wp_mean_error_to_hyperbolic_law (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0)
    (L : Measure (HyperbolicClass C)) [IsProbabilityMeasure L]
    (F : CompactGHP → ℝ) (hF : Measurable F) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ b, |F b| ≤ M) :
    |(∫ X, spatialAverage B C g n hs X r F ∂wpProbability G g n) -
        ∫ s, F (hyperbolicBall C s r) ∂L| ≤
      (2*M) * WP.V5.Local.Factorial.totalVariationDistance
        (wpBallLaw B C g n hs r) (ballLaw C L r) := by
  have : IsProbabilityMeasure (ballLaw C L r) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_hyperbolicBall C r).aemeasurable).mpr inferInstance
  have hh := wp_mean_error_le_two_mul_tv B C g n hs r hpos (ballLaw C L r) F hF M hM hbound
  simpa only [ballLaw, integral_map_of_stronglyMeasurable
    (measurable_hyperbolicBall C r) hF.stronglyMeasurable] using hh

end WP.V5.Local.SpatialBall
