import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes
import Papers.WP.Proof.Critical.SurvivingMixedVolumeRatios
import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Catalogue
import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Physical
import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Intersections
import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Pure
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ComponentImages

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT
open scoped UpperHalfPlane MatrixGroups ENNReal Topology Classical
namespace WP.V5.Stage1.AllPantsNeighborhood
open Set MeasureTheory Filter WP.RandomGeometry WP.Critical WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PantsCluster
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut WP.V5.Stage1.CutNeighborhood
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}

/-- Every original two-cusp pants waist in the WHOLE physical window [d,S]
is simultaneously enumerated, cut, and given a genuine embedded complete-core
neighborhood. The measurable exceptional event has the source critical rate.
No collar cutoff, assumed disjointness, assumed enumeration, chosen-lift TYPE,
or desired geometric/statistical source field occurs in the public context. -/
theorem all_original_pants_neighborhood_measurable_envelope
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,uT} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    {B0:SourceBundle A AC.complete_domain}(W0:ClassicalWPSource B0)(Slices:ClassicalBorderedSlices W0)
    (MI:MirzakhaniIntegration G H T)
    (d S radius:ℝ)(hd:0<d)(hdS:d<S)(hRadius:0≤radius)(c:ℝ)(hc:0<c) :
    ∃C:ℝ,0<C ∧ ∀n:ℕ→ℕ,Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)→
      ∃E:(g:ℕ)→Set (G.Moduli g (n g) (fun _=>0)),(∀ᶠg in atTop,
        MeasurableSet (E g) ∧ (wpProbability G g (n g)) (E g)≤ENNReal.ofReal (C*(g:ℝ)^(-1/2:ℝ)) ∧
        ∀X:G.Moduli g (n g) (fun _=>0),X∉E g→
        ∃(k:ℕ)(κ:Fin k→H.Primitive g (n g) X)(o:T.Orbit g (n g) k)(hκ:T.orbitMem o X κ)
          (leaf:Fin k→Fin (T.cut o).components),
          Function.Injective κ ∧
          (∀γ:H.Primitive g (n g) X,
            (H.length γ∈Icc d S ∧ ∃U:Finset (Fin (n g)),H.planarSide γ=some U ∧ U.card=2)↔
              ∃i,κ i=γ) ∧
          (∀i,PantsLeafData (T.cut o) i (leaf i)) ∧
          (∀i,H.length (κ i)∈Icc d S) ∧
          (∀i,(T.cut o).cuspSet {leaf i}=H.planarLabels (κ i)) ∧
          (∀(Q:IntrinsicPiece (A.model g (n g) X))
            (_QD:IntrinsicRegionData (A.model g (n g) X) Q)
            (_QB:IntrinsicBoundaryData (A.model g (n g) X) Q)
            (_hp:HasPantsTopology Q.model)
            (_hWin:∀j,Q.model.curves.length (Q.boundary.curve j)∈Icc d S),
            ∃i:Fin k,
              (∀j,Q.primitiveProjection (Q.boundary.curve j)=A.primitiveEquiv g (n g) X (κ i)) ∧
              Nonempty (SameImageCompletionData Q ((Cuts.cut o X κ hκ).piece (leaf i))) ∧
              Q.point '' intrinsicInterior Q.model=
                ((Cuts.cut o X κ hκ).piece (leaf i)).point ''
                  intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model ∧
              range Q.point=range ((Cuts.cut o X κ hκ).piece (leaf i)).point) ∧
          ∀l:SL2Lift (sourceDeck (A.model g (n g) X).surface),
          let B:=A.model g (n g) X
          let hB:=AC.complete_domain g (n g) X
          let _:=source_lift_discrete B.surface l
          let _:=source_lift_free B.surface l
          let F:=cutClasses B.surface hB B.curves l (physicalCut A X κ)
          (∃(z:Fin k→ℍ)(_hz:∀i,z i∈cutOpen l.group F),
            ∀i,sourceImage B hB l F (z i)=((Cuts.cut o X κ hκ).piece (leaf i)).point ''
              intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) ∧
          ∀(z:Fin k→ℍ)(_hz:∀i,z i∈cutOpen l.group F)
            (_hY:∀i,sourceImage B hB l F (z i)=((Cuts.cut o X κ hκ).piece (leaf i)).point ''
              intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model),
            Function.Injective (jointNeighborhoodProjection l.group (fun _:Fin k=>F) z (fun _=>radius)) ∧
            (∀i,InjOn (ambientMap l.group F (z i)) (coreNeighborhood l.group F (z i) radius)) ∧
            Pairwise (fun i j=>Disjoint
              (ambientMap l.group F (z i) '' coreNeighborhood l.group F (z i) radius)
              (ambientMap l.group F (z j) '' coreNeighborhood l.group F (z j) radius))) ∧
        Tendsto (fun g=>(wpProbability G g (n g)) (E g)) atTop (𝓝 0) ∧
        Tendsto (fun g=>(wpProbability G g (n g)).real (E g)ᶜ) atTop (𝓝 1) := by
  have hS:0≤S:=by linarith
  obtain ⟨C1,hC1,hInt⟩:=original_short_pants_intersection_envelope A T AC Cuts MI S hS c hc
  obtain ⟨C2,hC2,hNeigh⟩:=PurePantsNeighborhood.original_leaf_neighborhood_measurable_half_envelope_all_lifts
    A T AC Cuts W0 Slices MI d S radius hd hRadius c hc
  refine ⟨C1+C2,add_pos hC1 hC2,?_⟩
  intro n hn
  obtain ⟨E1,hE1⟩:=hInt n hn
  obtain ⟨E2,hE2⟩:=hNeigh n hn
  have hBound:∀ᶠg in atTop,(wpProbability G g (n g)) (E1 g∪E2 g)≤
      ENNReal.ofReal ((C1+C2)*(g:ℝ)^(-1/2:ℝ)):=by
    filter_upwards [hE1,hE2] with g h1 h2
    calc
      (wpProbability G g (n g)) (E1 g∪E2 g)≤
          (wpProbability G g (n g)) (E1 g)+(wpProbability G g (n g)) (E2 g):=measure_union_le _ _
      _≤ENNReal.ofReal (C1*(g:ℝ)^(-1/2:ℝ))+ENNReal.ofReal (C2*(g:ℝ)^(-1/2:ℝ)):=add_le_add h1.2.1 h2.2.1
      _=ENNReal.ofReal ((C1+C2)*(g:ℝ)^(-1/2:ℝ)):=by
        rw [←ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  have hZero:Tendsto (fun g:ℕ=>ENNReal.ofReal ((C1+C2)*(g:ℝ)^(-1/2:ℝ))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul critical_half_power_tendsto_zero)
  have hBad:Tendsto (fun g=>(wpProbability G g (n g)) (E1 g∪E2 g)) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZero
      (Eventually.of_forall (fun _=>bot_le)) hBound
  refine ⟨fun g=>E1 g∪E2 g,?_,hBad,?_⟩
  · filter_upwards [hE1,hE2,hBound,eventually_ge_atTop (3:ℕ)] with g h1 h2 hB hg3
    refine ⟨h1.1.union h2.1,hB,?_⟩
    intro X hX
    have hx1:X∉E1 g:=fun h=>hX (Or.inl h)
    have hx2:X∉E2 g:=fun h=>hX (Or.inr h)
    obtain ⟨k,κ,o,hκ,leaf,hinj,hEnum,hleaf,hWin,hLabels⟩:=finite_pants_window_cut T
      (by omega:1≤g) X d S (h1.2.2 X hx1)
    refine ⟨k,κ,o,hκ,leaf,hinj,hEnum,hleaf,hWin,hLabels,?_,?_⟩
    · intro Q QD QB hp hW
      exact catalogue_covers_actual_geodesic_pants A T AC Cuts (by omega:1≤g) X d S
        κ o hκ leaf hleaf hEnum Q QD QB hp hW
    · intro l
      dsimp only
      let B:=A.model g (n g) X
      let hB:=AC.complete_domain g (n g) X
      let _:=source_lift_discrete B.surface l
      let _:=source_lift_free B.surface l
      let F:=cutClasses B.surface hB B.curves l (physicalCut A X κ)
      have he:∀i:Fin k,∃(z:ℍ)(_hz:z∈cutOpen l.group F),
          sourceImage B hB l F z=((Cuts.cut o X κ hκ).piece (leaf i)).point ''
            intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model:=by
        intro i
        exact LeafNeighborhood.exists_original_component_native_image A T AC o X κ hκ l
          (Cuts.cut o X κ hκ) (leaf i)
      choose z hz hY using he
      refine ⟨⟨z,hz,hY⟩,?_⟩
      intro z' hz' hY'
      have hs:WP.Stable g (n g):=by unfold WP.Stable;omega
      have hJoint:=h2.2.2 X hx2 l k o κ hκ (B0.regularity g (n g) hs X) leaf hleaf hWin z' hz' hY'
      have hParts:=(joint_projection_injective_iff l.group (fun _:Fin k=>F) z' (fun _=>radius)).mp hJoint
      exact ⟨hJoint,hParts⟩
  · have hReal:Tendsto (fun g=>(wpProbability G g (n g)).real (E1 g∪E2 g)) atTop (𝓝 0):=by
      simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hBad
    have hOne:Tendsto (fun g=>1-(wpProbability G g (n g)).real (E1 g∪E2 g)) atTop (𝓝 1):=by
      simpa only [sub_zero] using tendsto_const_nhds.sub hReal
    apply hOne.congr'
    filter_upwards [hE1,hE2,(surviving_critical_cusps_tendsto n c hc hn).eventually_ge_atTop 1,
      eventually_ge_atTop (2:ℕ)] with g h1 h2 hn1 hg2
    let _:=WP.V5.CoefficientsVolume.actual_wp_probability P G g (n g)
      (by unfold WP.Stable;omega) hn1
    exact (probReal_compl_eq_one_sub (h1.1.union h2.1)).symm

end WP.V5.Stage1.AllPantsNeighborhood
