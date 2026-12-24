import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.CountEvents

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



/-- One vanishing event controls any fixed finite family of actual prefix
counts simultaneously, including the empty vector. This is not an assertion
that one prefix count identifies its entire restricted measure. -/
theorem actual_finite_prefix_count_mismatch_tendsto_zero_of_actual_eta_identity {P:WP.PsiTheory}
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
    (d:ℕ)(t:Fin d→Ioo (0:ℝ) (1/4)) :
    (∀g,MeasurableSet {X:G.Moduli g (n g) (fun _=>0)|
      (fun i=>sourcePositiveCountNat W hGraph R g (n g) (t i).val (t i).property.2 X)≠
        (fun i=>pantsEnergyCount H X (t i).val)}) ∧
    Tendsto (fun g=>(wpProbability G g (n g)).real
      {X:G.Moduli g (n g) (fun _=>0)|
        (fun i=>sourcePositiveCountNat W hGraph R g (n g) (t i).val (t i).property.2 X)≠
          (fun i=>pantsEnergyCount H X (t i).val)}) atTop (𝓝 0) := by
  classical
  have hsingle(i:Fin d):=actual_prefix_count_mismatch_tendsto_zero_of_actual_eta_identity
    G H A B W D hGraph R S RH b V hEta F T AC Cuts MI hE n c hc hn (t i).val (t i).property.1 (t i).property.2
  let E(g:ℕ)(i:Fin d):Set (G.Moduli g (n g) (fun _=>0)):=
    {X|sourcePositiveCountNat W hGraph R g (n g) (t i).val (t i).property.2 X≠
      pantsEnergyCount H X (t i).val}
  have he(g:ℕ):{X:G.Moduli g (n g) (fun _=>0)|
      (fun i=>sourcePositiveCountNat W hGraph R g (n g) (t i).val (t i).property.2 X)≠
        (fun i=>pantsEnergyCount H X (t i).val)}=⋃i,E g i:=by
    ext X
    simp only [E,mem_ofPred_eq,mem_iUnion]
    constructor
    · intro h
      by_contra hn
      apply h
      funext i
      by_contra hi
      exact hn ⟨i,hi⟩
    · rintro ⟨i,hi⟩ he
      exact hi (congrFun he i)
  refine ⟨fun g=>by rw [he];exact MeasurableSet.iUnion fun i=>(hsingle i).1 g,?_⟩
  have hsum:Tendsto (fun g=>∑i:Fin d,(wpProbability G g (n g)).real (E g i)) atTop (𝓝 0):=by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _=>(hsingle i).2)
  apply squeeze_zero' (Eventually.of_forall fun g=>measureReal_nonneg) ?_ hsum
  filter_upwards [eventually_ge_atTop (2:ℕ)] with g hgen
  have hs:WP.Stable g (n g):=by unfold WP.Stable;omega
  let _:=wpProbability_isProbabilityMeasure G g (n g) hs (R.uniformRegularity.1 g (n g) hs)
  rw [he]
  exact measureReal_iUnion_fintype_le (E g)

end WP.V5.Stage1.SharpCountMatching
