import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Positive
import Papers.WP.Proof.Geometry.ActualOriginalLeafGenerators.Failure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w uT
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PurePantsNeighborhood
open Set WP.RandomGeometry WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.FN WP.V5.Local.TupleAnnular WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.ClusterHulls WP.V5.Local.SupportCosets
open WP.V5.Local.FilledComponent WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.LeafGenerators WP.V5.Stage1.CutNeighborhood
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable {Psi:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} Psi}{H:HyperbolicCurveGeometry.{u,v,w} G}

/-- A failure in ANY coherent lift is recorded using an INDEPENDENT
normal coherent lift of the SAME original source. The physical actual
support bridges the lifts; no spin equality or conjugacy is asserted. -/
theorem uniform_original_failure_any_recording_lift_domination
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,uT} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    (R₀:CofiniteSurfaceGroup)(P₀:PeripheralSystem R₀.val 3)(pants₀:ReferencePants R₀ P₀ 0)
    (d S:ℝ)(hd₀:0<d) :
    ∃K:ℝ,0<K ∧ ∀(g n k:ℕ)(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
      (κ:Fin k→H.Primitive g n X)(hκ:T.orbitMem o X κ)
      (_hB:DeckRegularity (A.model g n X).surface)(l:SL2Lift (sourceDeck (A.model g n X).surface)),
    let B:=A.model g n X
    let hc:=AC.complete_domain g n X
    let _:=source_lift_discrete B.surface l
    let _:=source_lift_free B.surface l
    let F:=cutClasses B.surface hc B.curves l (physicalCut A X κ)
    ∀recordingLift:SL2Lift (sourceDeck B.surface),
    let _:=source_lift_discrete B.surface recordingLift
    let _:=source_lift_free B.surface recordingLift
    ∀(beta:Fin n≃ParabolicCuspClass recordingLift.group)
      (leaf:Fin k→Fin (T.cut o).components)(_hleaf:∀i,PantsLeafData (T.cut o) i (leaf i))
      (_hWaist:∀i,H.length (κ i)∈Icc d S)(z:Fin k→ℍ)(_hz:∀i,z i∈cutOpen l.group F)
      (_hY:∀i,sourceImage B hc l F (z i)=((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model)
      (radius:ℝ),0≤radius→
      let A0:=2*(2*(K+4*radius)*(8+8^2))
      let M:=WP.V5.Stage1.JointTopology.eulerCap A0
      M+2<g→
      ¬Function.Injective (jointNeighborhoodProjection l.group (fun _:Fin k=>F) z (fun _=>radius))→
      (1:ENNReal)≤poolCount B hc recordingLift beta A0 (M:ℝ) (M+2) := by
  obtain ⟨K,hK,hBad⟩:=uniform_original_neighborhood_failure_bad_carrier A T AC Cuts R₀ P₀ pants₀ d S hd₀
  refine ⟨K,hK,?_⟩
  dsimp only
  intro g n k o X κ hκ hB l recordingLift beta leaf hleaf hWaist z hz hY radius hRadius hLarge hFail
  obtain ⟨a,SP,W,s,_hTuple,hGt,hArea,hPer,_hEuler,_hComplex,_hNo,_hBound⟩:=
    hBad g n k o X κ hκ hB l leaf hleaf hWaist z hz hY radius hRadius hFail
  let B:=A.model g n X
  let hc:=AC.complete_domain g n X
  let Q:=clusterSupport B hc hB (shortBasedWords a) W SP s.val s.property
  have hne:(Q.piece.point '' intrinsicInterior Q.piece.model).Nonempty:=
    filledInterior_nonempty B hc hB (shortBasedWords a) W SP s
  exact WP.V5.Stage1.BadCarrierRecord.actual_bad_piece_true_pool_positive B hc recordingLift beta Q.piece Q.region Q.boundary hne hGt
    (2*(2*(K+4*radius)*(8+8^2))) (2*(2*(K+4*radius)*(8+8^2))) hArea hPer
    g (A.topology g n X).1 (A.cusped g n X) hLarge

end WP.V5.Stage1.PurePantsNeighborhood
