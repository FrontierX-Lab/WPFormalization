import Papers.WP.Proof.Spectral.WeilPetersson.SourceCutCompatibility

/-! TEMPORARY PAPER-NEW STATEMENT, not a proof delivery. The normal full WP
source and all geometric compatibility are explicit. Every new limit remains
a conclusion, including model-intensity local finiteness. No Blueprint attribute. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Wrappers
open Set MeasureTheory Filter
open scoped ENNReal Topology
open WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
universe u v w z
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B : WP.V5.Local.Joint.SourceBundle A hc}

/-- ONE PPP law supplies the total process, the joint residual/cuspidal limit,
and the gap. All expected-measure integrability remains a conclusion. -/
def JoinedCriticalConclusion (S : SourceSequence B) (C : ProcessCertificates B S)
    (D : CuspSequenceData B S) (Csplit : SplitCountingCertificates B S D)
    (c : ℝ) (hE : ModelEnergyRange)
    (hν : IsFiniteMeasureOnCompacts (energyIntensity c hE)) : Prop :=
  letI := hν
  ∃ Q : ProbabilityMeasure (WP.Probability.PointMeasure ActualOperator.LowEnergy),
    WP.Probability.IsPoissonPointProcessLawAllFinite _ (energyIntensity c hE) Q ∧
    WP.Probability.LawConverges S.sourceMeasure (sourcePoint B S C) Q id ∧
    MeanVagueLimit _ S.sourceMeasure (sourcePoint B S C) (energyIntensity c hE) ∧
    Measurable firstGap ∧
    WP.Probability.LawConverges S.sourceMeasure S.gap Q firstGap ∧
    (Q : Measure _) {ξ | 0 < firstGap ξ ∧ firstGap ξ < 1 / 4} = 1 ∧
    (∀ t : ℝ, 0 ≤ t → t < 1 / 4 →
      (Q : Measure _) {ξ | t < firstGap ξ} =
        ENNReal.ofReal (Real.exp (-((energyIntensity c hE)
          {e : ActualOperator.LowEnergy | e.val ≤ t}).toReal))) ∧
    WP.Probability.LawConverges S.sourceMeasure
      (fun i X => (residualSourcePoint B S D Csplit i X, cuspidalSourcePoint B S D Csplit i X))
      Q (fun ξ => (ξ, zeroLowPoint)) ∧
    MeanVagueLimit _ S.sourceMeasure (residualSourcePoint B S D Csplit) (energyIntensity c hE) ∧
    MeanVagueLimit _ S.sourceMeasure (cuspidalSourcePoint B S D Csplit) 0


end WP.V5.Task2.CriticalMoving.Wrappers
