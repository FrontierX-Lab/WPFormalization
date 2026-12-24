import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.CountTransfer
import Papers.WP.Proof.Probability.LowEnergyPrefixLaw.Classical
import Papers.WP.Proof.Probability.LowEnergyFinitePPP.JointLaw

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

/-- The SAME literal actual positive spectral point process converges to the
model-energy PPP. All actual/model matching and the eta identity are consumed
as proved theorems; only the independently registered generic point-law
criterion is deferred ordinary probability. -/
theorem source_actual_exceptional_point_process {P:WP.PsiTheory}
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
        IsPoissonPointProcessLawAllFinite ActualOperator.LowEnergy (energyIntensity c hE) Q ∧
        LawConverges (fun g=>wpProbability G g (n g))
          (fun g=>sourceActualPoint W hGraph R g (n g)) Q id := by
  obtain ⟨hnu,Q,hQ,hcounts⟩:=source_actual_joint_prefix_count_laws G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE n c hc hn
  let _:=hnu
  refine ⟨hnu,Q,hQ,EnergyFinitePPP.lowEnergy_poisson_allFinite _ Q hQ,?_⟩
  apply WP.Probability.LowEnergyPrefixLaw.closed_prefix_joint_law
    (fun g=>wpProbability G g (n g)) (fun g=>sourceActualPoint W hGraph R g (n g))
  · exact WP.Spectral.wpProbability_eventually_probability P G n
      ((surviving_critical_cusps_tendsto n c hc hn).eventually_ge_atTop 1)
  · exact Eventually.of_forall (fun g=>(sourceActualPoint_measurable W hGraph R g (n g)).aemeasurable)
  · intro d t _hnull
    exact hcounts d t

end WP.V5.Stage1.ActualPointProcessMatching
