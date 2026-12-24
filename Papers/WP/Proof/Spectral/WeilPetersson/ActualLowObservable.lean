import Papers.WP.Proof.Spectral.WeilPetersson.ActualLowCounting
import Papers.WP.Proof.Probability.PointMeasureMapping

/-! Package the literal positive spectrum and its physical rescaling directly
from Borel evaluation on the fixed source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set MeasureTheory WP.Probability
open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open scoped ENNReal NNReal

local instance : LocallyCompactSpace ActualOperator.LowEnergy :=
  isLocallyClosed_Ico.locallyCompactSpace

private theorem package_borel {E Ω : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]
    (μ : Ω → Measure E) (h : ∀ X, CountingCertificate E (μ X))
    (hm : ∀ S, MeasurableSet S → Measurable (fun X => μ X S)) :
    Measurable (fun X => packageMeasure E (μ X) (h X)) := by
  let _ : SecondCountableTopology (PointMeasure E) :=
    (pointMeasure_vague_metrizable_secondCountable E).2
  let κ : ProbabilityTheory.Kernel Ω E := ⟨μ, Measure.measurable_of_measurable_coe _ hm⟩
  apply CountReconstruction.pointMeasure_measurable_of_integrals
  intro f
  exact (f.continuous.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B : WP.V5.Local.Joint.SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)

theorem source_low_and_scaled_measurable (g n : ℕ) (hs : WP.Stable g n)
    (R : SpectralObservableSpecification (literalFamily W hGraph g n hs)) :
    Measurable (actualLowPoint (literalFamily W hGraph g n hs)
      (source_low_counting W hGraph g n hs)) ∧
    Measurable (actualScaledPoint (literalFamily W hGraph g n hs) P g n
      (source_scaled_counting W hGraph g n hs)) := by
  refine ⟨package_borel _ (source_low_counting W hGraph g n hs) R.1, ?_⟩
  apply package_borel _ (source_scaled_counting W hGraph g n hs)
  intro S hS
  have hm : Measurable (scaleEnergy _ (supercriticalScale_nonnegative P g n)) :=
    (measurable_const.mul measurable_subtype_coe).subtype_mk
  simp only [actualScaledMeasure, Measure.map_apply hm hS]
  exact R.1 _ (hm hS)

end WP.V5.Task2.CriticalMoving.Wrappers
