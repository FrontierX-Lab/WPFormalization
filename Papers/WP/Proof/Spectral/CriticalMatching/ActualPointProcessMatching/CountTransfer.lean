import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.ModelJointCounts
import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.ActualPoints
import Papers.WP.Proof.Spectral.CriticalMatching.ActualEtaMatching.Source
import Papers.WP.Proof.Probability.LawConvergenceBadEvent

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.ActualPointProcessMatching
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Spectral.NormalQuadraticWaist WP.V5.Stage1.HuangPrefixCDF
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualSpectralDeficit
open scoped ENNReal _root_.Topology


open WP.V5.Stage1.SharpCountMatching WP.V5.Spectral.NativeFullAssembly
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry

open WP.Critical WP.Probability WP.V5.Stage1.ActualEtaMatching WP.V5.Stage1.GoodPantsLowerCount

/-- Actual joint integer count laws. The same genuine model PPP is used for
all finite threshold vectors; actual/model mismatch is proved internally. -/
theorem source_actual_joint_prefix_count_laws {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)
    (S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
    (b:HuangBump)
    (FS:SchulzeExact.NormalSourceFamily)(BG:∀s:Waist,CoreGeodesicBackground s)
    (J:PlanarJordanClassics)(PC:PlanarRegionClassics)
    (F:ActualFunnelFamily)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A.ambient T)
    (Cuts:ActualCutRealizationData A.ambient T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (RG:MulticurveRestrictionGeometry G H T)(hE:ModelEnergyRange)(n:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
 :
    ∃ hnu:IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∃ Q:ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
        (let _:=hnu;IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE) Q) ∧
        ∀(d:ℕ)(t:Fin d→Ioo (0:ℝ) (1/4)),
          LawConverges (fun g=>wpProbability G g (n g))
            (fun g X i=>(sourceActualPoint W hGraph R g (n g) X).count ActualOperator.LowEnergy
              (ModelGap.lowPrefixWindow (t i).val (t i).property.2)) Q
            (fun (ξ:PointMeasure ActualOperator.LowEnergy) i=>ξ.count ActualOperator.LowEnergy
              (ModelGap.lowPrefixWindow (t i).val (t i).property.2)) := by
  obtain ⟨hnu,Q,hQ,hModel⟩:=original_joint_literal_model_count_laws H A.ambient T AC Cuts MI RG hE c hc n hn
  refine ⟨hnu,Q,hQ,?_⟩
  intro d t
  have hmatch:=source_actual_finite_prefix_count_matching G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI hE n c hc hn d t
  have hp:=WP.Spectral.wpProbability_eventually_probability P G n
    ((surviving_critical_cusps_tendsto n c hc hn).eventually_ge_atTop 1)
  have hactual(g:ℕ):Measurable (fun (X:G.Moduli g (n g) (fun _=>0)) (i:Fin d)=>
      sourcePositiveCountNat W hGraph R g (n g) (t i).val (t i).property.2 X):=
    Measurable.of_eval (fun i=>sourcePositiveCountNat_measurable W hGraph R g (n g) (t i).val (t i).property.2)
  have hmodel(g:ℕ):Measurable (fun (X:G.Moduli g (n g) (fun _=>0)) (i:Fin d)=>pantsEnergyCount H X (t i).val):=
    Measurable.of_eval (fun i=>PantsEnergy.pantsEnergyCount_measurable_below_quarter H (t i).val (t i).property.2)
  have htransfer:=lawConverges_of_eq_off_bad_events
    (fun g=>wpProbability G g (n g))
    (fun g X i=>sourcePositiveCountNat W hGraph R g (n g) (t i).val (t i).property.2 X)
    (fun _ X i=>pantsEnergyCount H X (t i).val)
    (Q:Measure (PointMeasure ActualOperator.LowEnergy))
    (fun ξ i=>ξ.count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow (t i).val (t i).property.2))
    hp (Eventually.of_forall (fun g=>(hactual g).aemeasurable))
    (Eventually.of_forall (fun g=>(hmodel g).aemeasurable))
    (fun g=>{X:G.Moduli g (n g) (fun _=>0)|
      (fun i=>sourcePositiveCountNat W hGraph R g (n g) (t i).val (t i).property.2 X)≠
        (fun i=>pantsEnergyCount H X (t i).val)})
    (Eventually.of_forall hmatch.1)
    (Eventually.of_forall (fun _ _ h=>not_not.mp h)) hmatch.2 (hModel d t)
  simpa only [sourceActualPoint_prefix] using htransfer

end WP.V5.Stage1.ActualPointProcessMatching
