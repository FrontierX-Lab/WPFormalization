import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.ActualMatching
import Papers.WP.Proof.Critical.ModelEnergyGap.GapVoid

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.SharpCountMatching
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Spectral.NormalQuadraticWaist WP.V5.Stage1.HuangPrefixCDF
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualSpectralDeficit
open scoped ENNReal _root_.Topology


local instance : LocallyCompactSpace ActualOperator.LowEnergy :=
  isLocallyClosed_Ico.locallyCompactSpace

section ActualInteger
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}
  {hc:CompleteAmbient A}{B:SourceBundle A hc}(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)

/-- The genuine integer multiplicity of the SAME actual compact closed
prefix; this only selects the existing PointMeasure count, not an eigenvalue
surrogate. The unstable finite prefix is the original zero convention. -/
def sourcePositiveCountNat (g n:ℕ)(t:ℝ)(ht:t<1/4)(X:G.Moduli g n (fun _=>0)) : ℕ :=
  if hs:WP.Stable g n then
    (actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).count
      ActualOperator.LowEnergy (ModelGap.lowPrefixWindow t ht)
  else 0

lemma sourcePositiveCountNat_cast (g n:ℕ)(t:ℝ)(ht:t<1/4)(X:G.Moduli g n (fun _=>0)) :
    (sourcePositiveCountNat W hGraph R g n t ht X:ENNReal)=
      sourcePositiveCount W hGraph R g n t X := by
  classical
  by_cases hs:WP.Stable g n
  · rw [sourcePositiveCountNat,dite_eq_left hs,sourcePositiveCount_of_stable W hGraph R g n hs]
    exact (WP.Probability.PointMeasure.count_spec _ _ _).symm
  · simp only [sourcePositiveCountNat,sourcePositiveCount,dite_eq_right hs,Nat.cast_zero]

lemma sourcePositiveCountNat_measurable (g n:ℕ)(t:ℝ)(ht:t<1/4) :
    Measurable (sourcePositiveCountNat W hGraph R g n t ht) := by
  classical
  by_cases hs:WP.Stable g n
  · have he:sourcePositiveCountNat W hGraph R g n t ht=(fun X=>
      (actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).count
        ActualOperator.LowEnergy (ModelGap.lowPrefixWindow t ht)):=by
      funext X
      exact dite_eq_left hs
    rw [he]
    exact (WP.Probability.pointMeasure_vague_count_measurable (ModelGap.lowPrefixWindow t ht)).comp
      (R.lowMeasurable g n hs)
  · have he:sourcePositiveCountNat W hGraph R g n t ht=(fun _=>0):=by
      funext X
      exact dite_eq_right hs
    rw [he]
    exact measurable_const

lemma sourcePositiveCountNat_real (g n:ℕ)(t:ℝ)(ht:t<1/4)(X:G.Moduli g n (fun _=>0)) :
    (sourcePositiveCountNat W hGraph R g n t ht X:ℝ)=
      (sourcePositiveCount W hGraph R g n t X).toReal := by
  simpa only [ENNReal.toReal_natCast] using congrArg ENNReal.toReal
    (sourcePositiveCountNat_cast W hGraph R g n t ht X)
end ActualInteger

lemma nat_ne_implies_one_le_abs_sub (a b:ℕ)(h:a≠b) : 1 ≤ |(a:ℝ)-(b:ℝ)| := by
  rcases lt_or_gt_of_ne h with h|h
  · have h1:(a:ℝ)+1≤b:=by exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_of_nonpos (by linarith:(a:ℝ)-(b:ℝ)≤0)]
    linarith
  · have h1:(b:ℝ)+1≤a:=by exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_of_nonneg (by linarith:0≤(a:ℝ)-(b:ℝ))]
    linarith

/-- Integer rigidity turns an honest L1 error into an exact-count bad event. -/
lemma nat_count_mismatch_probability_le_L1 {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)[IsFiniteMeasure μ](N Z:Ω→ℕ)
    (hI:Integrable (fun X=>|(N X:ℝ)-(Z X:ℝ)|) μ) :
    μ.real {X|N X≠Z X}≤∫X,|(N X:ℝ)-(Z X:ℝ)| ∂μ := by
  have hm:=mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun X=>abs_nonneg ((N X:ℝ)-(Z X:ℝ))) hI (1:ℝ)
  simp only [one_mul] at hm
  exact (measureReal_mono (fun X hX=>nat_ne_implies_one_le_abs_sub (N X) (Z X) hX)).trans hm


/-- Exact integer prefix-count matching in probability on the original WP
source spaces. No point-law or mismatch estimate is assumed. -/
theorem actual_prefix_count_mismatch_tendsto_zero_of_actual_eta_identity {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)
    (S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
    (b:HuangBump)(V:ActualExceptionalRealization G H A b)
    (hEta:V.measureOnReal=physicalModelMultiplierMeasure b)
    (F:ActualFunnelFamily)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A.ambient T)
    (Cuts:ActualCutRealizationData A.ambient T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (hE:ModelEnergyRange)(n:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (t:ℝ)(ht0:0 < t)(ht4:t<1/4) :
    (∀g,MeasurableSet {X:G.Moduli g (n g) (fun _=>0)|
      sourcePositiveCountNat W hGraph R g (n g) t ht4 X≠pantsEnergyCount H X t}) ∧
    Tendsto (fun g=>(wpProbability G g (n g)).real
      {X:G.Moduli g (n g) (fun _=>0)|sourcePositiveCountNat W hGraph R g (n g) t ht4 X≠
        pantsEnergyCount H X t}) atTop (𝓝 0) := by
  obtain ⟨hI,hL1⟩:=actual_prefix_L1_matching_of_actual_eta_identity G H A B W D hGraph R S RH b V hEta F T AC Cuts MI hE n c hc hn t ht0 ht4
  refine ⟨fun g=>(measurableSet_eq_fun (sourcePositiveCountNat_measurable W hGraph R g (n g) t ht4)
    (PantsEnergy.pantsEnergyCount_measurable_below_quarter H t ht4)).compl,?_⟩
  apply squeeze_zero' (Eventually.of_forall fun g=>measureReal_nonneg)
    (g:=fun g=>∫X:G.Moduli g (n g) (fun _=>0),
      |(sourcePositiveCount W hGraph R g (n g) t X).toReal-(pantsEnergyCount H X t:ℝ)|
      ∂wpProbability G g (n g)) ?_ hL1
  filter_upwards [hI,eventually_ge_atTop (2:ℕ)] with g hg hgen
  have hs:WP.Stable g (n g):=by unfold WP.Stable;omega
  let _:=wpProbability_isProbabilityMeasure G g (n g) hs (R.uniformRegularity.1 g (n g) hs)
  have hi:Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
    |(sourcePositiveCountNat W hGraph R g (n g) t ht4 X:ℝ)-(pantsEnergyCount H X t:ℝ)|)
    (wpProbability G g (n g)):=by
      simpa only [sourcePositiveCountNat_real] using hg.2
  simpa only [sourcePositiveCountNat_real] using nat_count_mismatch_probability_le_L1
    (wpProbability G g (n g)) (sourcePositiveCountNat W hGraph R g (n g) t ht4)
    (fun X=>pantsEnergyCount H X t) hi

end WP.V5.Stage1.SharpCountMatching
