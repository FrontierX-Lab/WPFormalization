import Papers.WP.Proof.Spectral.Joint.MeasurableCoreSpectrum
import Papers.WP.Proof.Spectral.Joint.MeasurableCoreActual
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralSplit
import Papers.WP.Proof.Spectral.WeilPetersson.ActualLowObservable

/-! Borel low and gap observables of the lift, and recovery of the cusp
count from the actual total and residual finite measures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set MeasureTheory WP.Probability
open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.CriticalMatching
open scoped ENNReal NNReal

local instance : LocallyCompactSpace ActualOperator.LowEnergy :=
  isLocallyClosed_Ico.locallyCompactSpace

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B : WP.V5.Local.Joint.SourceBundle A hc}
  (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)

/-- The measurable deck-group state of the same WP source suffices for
both observables of its literal Laplacian. -/
theorem source_actual_spectral_observables (g n : ℕ) (st : WP.Stable g n) :
    SpectralObservableSpecification (literalFamily W hG g n st) :=
  spectralObservable_of_measurableCore _
    (liftedMeasurableCore _ (B.measurableGroup g n st).subtype_mk)

private theorem low_point_measurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Ω → Measure ActualOperator.LowEnergy)
    (h : ∀ X, CountingCertificate ActualOperator.LowEnergy (μ X))
    (hm : ∀ S, MeasurableSet S → Measurable (fun X => μ X S)) :
    Measurable (fun X => packageMeasure _ (μ X) (h X)) := by
  let _ : SecondCountableTopology (PointMeasure ActualOperator.LowEnergy) :=
    (pointMeasure_vague_metrizable_secondCountable _).2
  let κ : ProbabilityTheory.Kernel Ω ActualOperator.LowEnergy :=
    ⟨μ, Measure.measurable_of_measurable_coe _ hm⟩
  apply CountReconstruction.pointMeasure_measurable_of_integrals
  intro f
  exact (f.continuous.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable

/-- Splitting the actual total measure recovers the cusp observable on every
Borel set. The total is finite on the full half-open interval. -/
theorem source_spectral_regularity_of_residual_eval
    (hmass : ∀ g n, WP.Stable g n → G.wpMeasure g n (fun _ => 0) univ ≠ 0)
    (hr : ∀ g n st (S : Set ActualOperator.LowEnergy), MeasurableSet S →
      Measurable (fun X => Cusps.residualLowMeasure ((literalCuspData W hG).atlas g n st X)
        (hG g n st X) S)) :
    SpectralClassicalRegularity W hG := by
  have obs := source_actual_spectral_observables W hG
  have hcusp (g n : ℕ) (st : WP.Stable g n) (S : Set ActualOperator.LowEnergy)
      (hS : MeasurableSet S) :
      Measurable (fun X => Cusps.cuspidalLowMeasure ((literalCuspData W hG).atlas g n st X)
        (hG g n st X) S) := by
    convert ((obs g n st).1 S hS).sub (hr g n st S hS) using 1
    funext X
    let Γ := (sourceLift W g n st X).group
    let D := (literalCuspData W hG).atlas g n st X
    let h := hG g n st X
    have hf : Cusps.residualLowMeasure D h S ≠ ⊤ := by
      apply ne_of_lt
      apply lt_of_le_of_lt (residualLowMeasure_le_total Γ D h S)
      apply lt_of_le_of_lt (measure_mono (t := {e | e.val ≤ (1/4 : ℝ)})
        (fun e _ => e.property.2.le))
      exact actualLowMeasure_window_lt_top Γ h (1/4)
    have hs := (literal_source_spectralSplit W hG g n st X).2.2.2
    have hh := congrArg (fun m : Measure ActualOperator.LowEnergy => m S) hs
    exact (ENNReal.add_sub_cancel_left hf).symm.trans
      (congrArg (fun m => m - Cusps.residualLowMeasure D h S)
        ((Measure.add_apply _ _ S).symm.trans hh.symm))
  have ha := source_cusp_counting W hG
  exact {
    lowCounting := source_low_counting W hG
    lowMeasurable := fun g n st =>
      (source_low_and_scaled_measurable W hG g n st (obs g n st)).1
    gapMeasurable := fun g n st => (obs g n st).2
    residualCounting := fun g n st X => (ha g n st X).1
    cuspidalCounting := fun g n st X => (ha g n st X).2.1
    residualMeasurable := fun g n st => low_point_measurable _ _ (hr g n st)
    cuspidalMeasurable := fun g n st => low_point_measurable _ _ (hcusp g n st)
    splitIdentification := literal_source_spectralSplit W hG
    uniformRegularity := ⟨hmass, fun g n st ε _ _ =>
      ⟨hcusp g n st _ (by
          exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_subtype_coe).inter
            (measurableSet_le measurable_subtype_coe (measurable_const (a := 1/4 - ε)))),
       fun X => (ha g n st X).2.2 ε⟩⟩
    scaledCounting := source_scaled_counting W hG
    scaledMeasurable := fun g n st =>
      (source_low_and_scaled_measurable W hG g n st (obs g n st)).2 }

end WP.V5.Task2.CriticalMoving.Wrappers
