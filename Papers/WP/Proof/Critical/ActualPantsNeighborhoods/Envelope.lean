import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Failure
import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Expectation
import Math.Probability.MeasurableMajorantRate

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w uT
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
namespace WP.V5.Stage1.BadCarrierRecord
open Set MeasureTheory Filter WP.RandomGeometry WP.Critical WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut WP.V5.Stage1.CutNeighborhood
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable {Psi:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} Psi}{H:HyperbolicCurveGeometry.{u,v,w} G}

/-- A measurable bad-event envelope of the literal original neighborhoods,
with the original critical half-power rate. The same source/cut/leaf/chamber
family is quantified AFTER the good event. No embedding, disjointness,
record, moment, counting or probability conclusion is a source field. -/
theorem original_leaf_neighborhood_measurable_half_envelope
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,uT} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    {B0:SourceBundle A AC.complete_domain}(W0:ClassicalWPSource B0)(Slices:ClassicalBorderedSlices W0)
    (MI:MirzakhaniIntegration G H T)
    (beta:∀g n:ℕ,∀_hg:WP.Stable g n,∀X:G.Moduli g n (fun _=>0),
      Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hlabels:∀g n(hg:WP.Stable g n),WP.V5.Stage1.TrueCutRecording.SourceLabelsAgree
      A AC.complete_domain (beta g n hg) W0 hg)
    (d S radius:ℝ)(hd:0<d)(hRadius:0≤radius)(c:ℝ)(hc:0<c) :
    ∃C:ℝ,0<C ∧ ∀n:ℕ→ℕ,Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)→
      ∃E:(g:ℕ)→Set (G.Moduli g (n g) (fun _=>0)),∀ᶠg in atTop,
        MeasurableSet (E g) ∧ (wpProbability G g (n g)) (E g)≤ENNReal.ofReal (C*(g:ℝ)^(-1/2:ℝ)) ∧
        ∀X:G.Moduli g (n g) (fun _=>0),X∉E g→
        let B:=A.model g (n g) X
        let hB:=AC.complete_domain g (n g) X
        let l:=chosenSourceLift B.surface
        let _:=source_lift_discrete B.surface l
        let _:=source_lift_free B.surface l
        ∀(k:ℕ)(o:T.Orbit g (n g) k)(κ:Fin k→H.Primitive g (n g) X)(hκ:T.orbitMem o X κ)
          (_hr:DeckRegularity B.surface),
        let F:=cutClasses B.surface hB B.curves l (physicalCut A X κ)
        ∀(leaf:Fin k→Fin (T.cut o).components)(_hleaf:∀i,PantsLeafData (T.cut o) i (leaf i))
          (_hWaist:∀i,H.length (κ i)∈Icc d S)(z:Fin k→ℍ)(_hz:∀i,z i∈cutOpen l.group F)
          (_hY:∀i,sourceImage B hB l F (z i)=((Cuts.cut o X κ hκ).piece (leaf i)).point ''
            intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model),
          Function.Injective (jointNeighborhoodProjection l.group (fun _:Fin k=>F) z (fun _=>radius)) := by
  have hs03:WP.Stable 0 3:=by norm_num [WP.Stable]
  let ref:=W0.typeData 0 3 hs03
  obtain ⟨K,hK,hDom⟩:=uniform_original_failure_true_pool_domination A T AC Cuts
    ref.reference ref.referencePeripheral ref.pants d S hd
  let A0:=2*(2*(K+4*radius)*(8+8^2))
  let M0:=WP.V5.Stage1.JointTopology.eulerCap A0
  have hA0:0≤A0:=by dsimp only [A0];positivity
  obtain ⟨C,hC,hMajor⟩:=actual_true_pool_uniform_half_majorant A T AC.complete_domain W0 Slices MI
    beta hlabels (M0+2) A0 (M0:ℝ) hA0 c hc
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨M,hM⟩:=hMajor n hn
  let E:(g:ℕ)→Set (G.Moduli g (n g) (fun _=>0)):=fun g=>
    toMeasurable (wpProbability G g (n g)) {X|1≤M g X}
  refine ⟨E,?_⟩
  filter_upwards [hM,eventually_ge_atTop (max 3 (M0+3))] with g hm hg0
  have hg3:3≤g:=le_trans (le_max_left _ _) hg0
  have hs:WP.Stable g (n g):=by unfold WP.Stable;omega
  have hLarge:M0+2<g:=by have:=le_trans (le_max_right 3 (M0+3)) hg0;omega
  refine ⟨measurableSet_toMeasurable _ _,?_,?_⟩
  · change (wpProbability G g (n g)) (toMeasurable _ {X|1≤M g X})≤_
    rw [measure_toMeasurable]
    have hMarkov:=meas_ge_le_lintegral_div hm.1 (by norm_num:(1:ENNReal)≠0) (by norm_num:(1:ENNReal)≠⊤)
    have hMarkov':(wpProbability G g (n g)) {X|1≤M g X}≤∫⁻X,M g X ∂wpProbability G g (n g):=by
      simpa only [div_one] using hMarkov
    exact hMarkov'.trans hm.2.2
  · intro X hX
    dsimp only
    intro k o κ hκ hr leaf hleaf hWaist z hz hY
    by_contra hFail
    have hPositive:=hDom g (n g) k o X κ hκ hr (chosenSourceLift (A.model g (n g) X).surface)
      (beta g (n g) hs X) leaf hleaf hWaist z hz hY radius hRadius hLarge hFail
    have hUpper:=hm.2.1 X
    simp only [dite_eq_left hs] at hUpper
    apply hX
    exact subset_toMeasurable (wpProbability G g (n g)) {X|1≤M g X} (hPositive.trans hUpper)

end WP.V5.Stage1.BadCarrierRecord
