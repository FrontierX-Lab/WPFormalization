import Papers.WP.Proof.Geometry.ActualOriginalLeafGenerators.PhysicalArea
import Papers.WP.Proof.Geometry.ActualPantsEndpointPair.Tuple
import Papers.WP.Proof.Geometry.ActualOriginalLeafGenerators.AtPoint
import Papers.WP.Proof.Geometry.ActualCollisionFilledCarrier.Area
import Papers.WP.Proof.Geometry.ActualCollisionCoreEscape.Original
import Papers.WP.Proof.Geometry.ActualFirstExteriorArcEndpoints.Initial
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Avoidance

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w uT
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.LeafGenerators
open Set MeasureTheory WP.RandomGeometry WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.CoreCover
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.FN WP.V5.Local.CoreMarking WP.V5.Local.CosetUnfolding
open WP.V5.Local.TupleAnnular WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut WP.V5.Stage1.LeafNeighborhood
open WP.V5.Stage1.PantsEndpointPair WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.CutNeighborhood
open WP.V5.Stage1.CollisionCoreEscape WP.V5.Stage1.CollisionCarrier WP.V5.Stage1.FinitePrimitive
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.ActualCutFibre WP.V5.CutCoreDictionary
variable {Psi:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} Psi}{H:HyperbolicCurveGeometry.{u,v,w} G}

/-- A genuine failure of the original pants neighborhoods PRODUCES an
actual bounded nonpants word-cluster support on that SAME original surface.
All original leaf/core completion and endpoint generators are supplied
internally. The carrier has strictly more than one pants area and retains
a specific original endpoint pants and its physical waist. -/
theorem uniform_original_subfamily_neighborhood_failure_bad_carrier
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,uT} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    (R₀:CofiniteSurfaceGroup)(P₀:PeripheralSystem R₀.val 3)(pants₀:ReferencePants R₀ P₀ 0)
    (d S:ℝ)(hd₀:0<d) :
    ∃K:ℝ,0<K ∧ ∀(g n k:ℕ)(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
      (κ:Fin k→H.Primitive g n X)(hκ:T.orbitMem o X κ)
      (hB:DeckRegularity (A.model g n X).surface)(l:SL2Lift (sourceDeck (A.model g n X).surface)),
    let B:=A.model g n X
    let hc:=AC.complete_domain g n X
    let _:=source_lift_discrete B.surface l
    let _:=source_lift_free B.surface l
    let F:=cutClasses B.surface hc B.curves l (physicalCut A X κ)
    ∀(leaf:Fin k→Fin (T.cut o).components)(_hleaf:∀i,PantsLeafData (T.cut o) i (leaf i))
      (_hWaist:∀i,H.length (κ i)∈Icc d S)(z:Fin k→ℍ)(_hz:∀i,z i∈cutOpen l.group F)
      (_hY:∀i,sourceImage B hc l F (z i)=((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model)
      (j : ℕ) (sel : Fin j → Fin k), Function.Injective sel →
      ∀ radius : ℝ,0≤radius→
      ¬Function.Injective (jointNeighborhoodProjection l.group (fun _:Fin j=>F) (z ∘ sel) (fun _=>radius))→
      ∃(a:Fin 4→PSL2)(SP:SupportingPieceClassics B hc)
        (W:WordRootFamily (sourceGroup B.surface hB) (shortBasedWords a))
        (s:SupportCluster B hc hB (shortBasedWords a) W),
        let Q:=clusterSupport B hc hB (shortBasedWords a) W SP s.val s.property
        let Lambda0:=2*(K+4*radius)*(8+8^2)
        (∃p:ℍ,∀i,a i∈(sourceGroup B.surface hB).val.group ∧ dist p (a i • p)≤K+4*radius) ∧
        ENNReal.ofReal (2*Real.pi)<Q.piece.model.surface.area univ ∧
        Q.piece.model.surface.area univ≤ENNReal.ofReal (2*Lambda0) ∧
        boundaryLength Q.piece.boundary≤2*Lambda0 ∧
        2≤Q.piece.model.negativeEuler ∧
        4≤2*Q.piece.model.genus+Q.piece.model.cusps+Q.piece.model.boundaries ∧
        ¬(Q.piece.model.genus=0 ∧ Q.piece.model.cusps=2 ∧ Q.piece.model.boundaries=1) ∧
        2*Q.piece.model.genus+Q.piece.model.cusps+Q.piece.model.boundaries≤
          Nat.ceil (max (2*Lambda0) 0/(2*Real.pi))+2 ∧
        ∃ i : Fin j,
          sourceImage B hc l F (z (sel i)) ⊆ filledInterior B hc hB (shortBasedWords a) W SP s ∧
          B.curves.trace (A.primitiveEquiv g n X (κ (sel i))) ⊆ range Q.piece.point := by
  obtain ⟨K,hK,hPairs⟩:=uniform_original_leaf_frontier_pair A T AC Cuts R₀ P₀ pants₀ d S hd₀
  refine ⟨K,hK,?_⟩
  dsimp only
  intro g n k o X κ hκ hB l leaf hleaf hWaist z hz hY j₀ sel hsel radius hRadius hFail
  let B:=A.model g n X
  let hc:=AC.complete_domain g n X
  let _:=source_lift_discrete B.surface l
  let _:=source_lift_free B.surface l
  let FB:=physicalCut A X κ
  let hsB:=physicalCut_simple A T AC o X κ hκ
  let hdB:=physicalCut_disjoint A T AC o X κ hκ
  let F:=cutClasses B.surface hc B.curves l FB
  let hs:=PrimitiveTransport.mappedFiniteCut_simple B.surface hc B.curves l FB hsB
  let hd:=PrimitiveTransport.mappedFiniteCut_disjoint B.surface hc B.curves l FB hdB
  have hComp:∀i,Nonempty (SameImageCompletionData
      (IntrinsicULift.sourceFiniteCutPiece B hc l FB hsB hdB (z i) (hz i))
      ((Cuts.cut o X κ hκ).piece (leaf i))):=fun i=>
    completion_at_original_component_image A T AC Cuts o X κ hκ l (leaf i) (z i) (hz i) (hY i)
  have hinj:∀i,InjOn (ambientMap l.group F (z i)) (coreImage l.group F (z i)):=by
    intro i
    obtain ⟨e⟩:=hComp i
    exact ambient_core_injective_of_completion A T AC Cuts o X κ hκ l (leaf i) (z i) (hz i) e
      (actual_pants_leaf_point_injective A T AC Cuts o X κ hκ i (leaf i) (hleaf i))
  have hpair:Pairwise (fun i j=>Disjoint
      (ambientMap l.group F (z i) '' coreImage l.group F (z i))
      (ambientMap l.group F (z j) '' coreImage l.group F (z j))) := by
    intro i j hij
    obtain ⟨ei⟩:=hComp i
    obtain ⟨ej⟩:=hComp j
    have hdis:Disjoint (range ((Cuts.cut o X κ hκ).piece (leaf i)).point)
        (range ((Cuts.cut o X κ hκ).piece (leaf j)).point):=
      actual_pants_leaf_closed_ranges_disjoint A T AC Cuts o X κ hκ leaf hleaf hij
    rw [←ambient_core_range_of_completion A T AC Cuts o X κ hκ l (leaf i) (z i) (hz i) ei,
      ←ambient_core_range_of_completion A T AC Cuts o X κ hκ l (leaf j) (z j) (hz j) ej] at hdis
    exact Set.disjoint_left.mpr (fun q hi hj=>Set.disjoint_left.mp hdis ⟨q,hi,rfl⟩ ⟨q,hj,rfl⟩)
  let q := z ∘ sel
  have hq (i : Fin j₀) : q i ∈ cutOpen l.group F := hz (sel i)
  have hinjQ (i : Fin j₀) : InjOn (ambientMap l.group F (q i)) (coreImage l.group F (q i)) :=
    hinj (sel i)
  have hpairQ : Pairwise (fun i j => Disjoint
      (ambientMap l.group F (q i) '' coreImage l.group F (q i))
      (ambientMap l.group F (q j) '' coreImage l.group F (q j))) :=
    fun _ _ hij => hpair (hsel.ne hij)
  obtain ⟨C0,D0,hCD0,p0,hp0,q0,hq0,hshort0⟩ :=
    short_pair_of_joint_neighborhood_failure l.group F q hq hpairQ radius hFail
  obtain ⟨C,D,hCD,b,ell,hEll,hEllR,hb,hp,hqD',_hAvoid,_hMin⟩ :=
    exists_shortest_selected_frontier_arc l.group F q hs hd hinjQ hpairQ C0 D0 hCD0 p0 q0 hp0 hq0
      (2*radius) hshort0
  obtain ⟨i₀,wC,hwC,heC,hYC⟩ := selected_component_source_data B hc l F q hq C
  obtain ⟨j₁,wD,hwD,heD,hYD⟩ := selected_component_source_data B hc l F q hq D
  let i := sel i₀
  let j := sel j₁
  have hpC:b 0∈frontier (pieceDomain l.group F wC):=heC ▸ hp
  have hqD:b ell∈frontier (pieceDomain l.group F wD):=heD ▸ hqD'
  obtain ⟨u0,u1,hU,hUP,hn⟩:=hPairs g n k o X κ hκ hB l leaf hleaf i (hWaist i)
    wC hwC (hYC.trans (hY i)) (b 0) hpC
  obtain ⟨v0,v1,hV,hVP,_hnV⟩:=hPairs g n k o X κ hκ hB l leaf hleaf j (hWaist j)
    wD hwD (hYD.trans (hY j)) (b ell) hqD
  have hDist:dist (b 0) (b ell)≤ell:=by rw [hb.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hEll]
  obtain ⟨a,_ha,hgen,hnon,hmem,hABound⟩:=two_endpoint_pairs_form_short_join _ _ u0 u1 v0 v1 hU hV
    (b 0) (b ell) K ell hDist (fun u hu=>(hUP u hu).2.2) (fun v hv=>(hVP v hv).2.2) hn
  have hGamma:∀t,a t∈(sourceGroup B.surface hB).val.group := by
    intro t
    rcases hmem t with ht|ht
    · exact subgroupPSL_le _ (cutStabilizer (sourceGroup B.surface hB) l F wC) ht
    · exact subgroupPSL_le _ (cutStabilizer (sourceGroup B.surface hB) l F wD) ht
  have hBound:∀t,dist (b 0) (a t • b 0)≤K+4*radius:=by
    intro t
    exact (hABound t).trans (by linarith)
  let SP:=originalSupportingPieces B hc l
  obtain ⟨W⟩:=exists_wordRootFamily (sourceGroup B.surface hB) (shortBasedWords a)
    (shortBasedWords_mem_group a _ hGamma)
  obtain ⟨s,x,_hx,_hle,hCores⟩:=noncyclic_tuple_carries_all_subcores B hc hB SP a hGamma W hnon
  have hSub:=hCores _ hgen.symm.le
  have hCoreC:=native_core_eq B hc hB l F hs hd wC hwC
  have hInclusion : sourceImage B hc l F wC ⊆
      filledInterior B hc hB (shortBasedWords a) W SP s := by
    change sourceIsometry B.surface hc l '' (OrbitSurface.projection l.group '' cutComponent l.group F wC) ⊆ _
    rintro _ ⟨_, ⟨x,hx,rfl⟩, rfl⟩
    rw [CoherentLift.sourceIsometry_projection]
    rw [← pieceDomain_interior_eq_component l.group F wC hwC,hCoreC] at hx
    apply hSub
    exact interior_mono (coreDomain_mono le_sup_left) hx
  have hLeaf : sourceImage B hc l F (z i) ⊆
      filledInterior B hc hB (shortBasedWords a) W SP s := hYC ▸ hInclusion
  have hWaistRetained : B.curves.trace (A.primitiveEquiv g n X (κ i)) ⊆
      range (clusterSupport B hc hB (shortBasedWords a) W SP s.val s.property).piece.point := by
    let Q := clusterSupport B hc hB (shortBasedWords a) W SP s.val s.property
    have hPhysical : range ((Cuts.cut o X κ hκ).piece (leaf i)).point ⊆ range Q.piece.point := by
      rw [intrinsic_point_range_eq_closure_interior _ (Cuts.region o X κ hκ (leaf i)),
        intrinsic_point_range_eq_closure_interior _ Q.region, ←hY i]
      exact closure_mono hLeaf
    rw [← actual_leaf_boundary_image_eq_waist A T AC Cuts o X κ hκ leaf hleaf i]
    exact (image_subset_range _ _).trans hPhysical
  have hArea:=actual_projected_core_area_le_support B hc hB l _ W SP s _ hSub
  have hStrict:=actual_join_core_area_strictly_larger l.group F hs hd q C D hCD
    (selected_component_closures_pairwise_disjoint l.group F q hinjQ hpairQ) _ _
    (heC.trans hCoreC)
    (heD.trans (native_core_eq B hc hB l F hs hd wD hwD))
    (lt_top_iff_ne_top.mpr (source_lift_finite_area B.surface hc l))
  let CAll : selectedComponents l.group F z := ⟨C.val, by
    obtain ⟨a,γ,h⟩ := C.property
    exact ⟨sel a,γ,h⟩⟩
  have hAreaC := selected_original_leaf_projected_core_area
    A T AC Cuts o X κ hκ l leaf hleaf z hz hY CAll
  change OrbitSurface.area l.group
    (OrbitSurface.projection l.group '' interior (componentClosure l.group F C.val)) = _ at hAreaC
  rw [hAreaC] at hStrict
  have hGt:=hStrict.trans_le hArea
  have hComplex:=complexity_ge_four_of_area_gt_two_pi _ hGt
  have hBudgets:=actual_tuple_cluster_budgets_at B hc hB l a W (b 0) (K+4*radius)
    (by positivity) hBound s
  have h8:(2:ℝ)*4=8:=by norm_num
  refine ⟨a,SP,W,s,⟨b 0,fun t=>⟨hGamma t,hBound t⟩⟩,hGt,?_,?_,
    hComplex.1,hComplex.2.1,hComplex.2.2,?_,i₀,hLeaf,hWaistRetained⟩
  · simpa only [Nat.cast_ofNat,h8] using hBudgets.1
  · simpa only [Nat.cast_ofNat,h8] using hBudgets.2.1
  · simpa only [Nat.cast_ofNat,h8] using hBudgets.2.2.2

/-- The selected-subfamily carrier theorem on the full original family. -/
theorem uniform_original_neighborhood_failure_bad_carrier
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,uT} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    (R₀:CofiniteSurfaceGroup)(P₀:PeripheralSystem R₀.val 3)(pants₀:ReferencePants R₀ P₀ 0)
    (d S:ℝ)(hd₀:0<d) :
    ∃K:ℝ,0<K ∧ ∀(g n k:ℕ)(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
      (κ:Fin k→H.Primitive g n X)(hκ:T.orbitMem o X κ)
      (hB:DeckRegularity (A.model g n X).surface)(l:SL2Lift (sourceDeck (A.model g n X).surface)),
    let B:=A.model g n X
    let hc:=AC.complete_domain g n X
    let _:=source_lift_discrete B.surface l
    let _:=source_lift_free B.surface l
    let F:=cutClasses B.surface hc B.curves l (physicalCut A X κ)
    ∀(leaf:Fin k→Fin (T.cut o).components)(_hleaf:∀i,PantsLeafData (T.cut o) i (leaf i))
      (_hWaist:∀i,H.length (κ i)∈Icc d S)(z:Fin k→ℍ)(_hz:∀i,z i∈cutOpen l.group F)
      (_hY:∀i,sourceImage B hc l F (z i)=((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model)
      (radius:ℝ),0≤radius→
      ¬Function.Injective (jointNeighborhoodProjection l.group (fun _:Fin k=>F) z (fun _=>radius))→
      ∃(a:Fin 4→PSL2)(SP:SupportingPieceClassics B hc)
        (W:WordRootFamily (sourceGroup B.surface hB) (shortBasedWords a))
        (s:SupportCluster B hc hB (shortBasedWords a) W),
        let Q:=clusterSupport B hc hB (shortBasedWords a) W SP s.val s.property
        let Lambda0:=2*(K+4*radius)*(8+8^2)
        (∃p:ℍ,∀i,a i∈(sourceGroup B.surface hB).val.group ∧ dist p (a i • p)≤K+4*radius) ∧
        ENNReal.ofReal (2*Real.pi)<Q.piece.model.surface.area univ ∧
        Q.piece.model.surface.area univ≤ENNReal.ofReal (2*Lambda0) ∧
        boundaryLength Q.piece.boundary≤2*Lambda0 ∧
        2≤Q.piece.model.negativeEuler ∧
        4≤2*Q.piece.model.genus+Q.piece.model.cusps+Q.piece.model.boundaries ∧
        ¬(Q.piece.model.genus=0 ∧ Q.piece.model.cusps=2 ∧ Q.piece.model.boundaries=1) ∧
        2*Q.piece.model.genus+Q.piece.model.cusps+Q.piece.model.boundaries≤
          Nat.ceil (max (2*Lambda0) 0/(2*Real.pi))+2 ∧
        ∃ i : Fin k,
          sourceImage B hc l F (z i) ⊆ filledInterior B hc hB (shortBasedWords a) W SP s ∧
          B.curves.trace (A.primitiveEquiv g n X (κ i)) ⊆ range Q.piece.point := by
  obtain ⟨K,hK,h⟩ :=
    uniform_original_subfamily_neighborhood_failure_bad_carrier A T AC Cuts R₀ P₀ pants₀ d S hd₀
  refine ⟨K,hK,?_⟩
  dsimp only
  intro g n k o X κ hκ hB l leaf hleaf hWaist z hz hY radius hRadius hFail
  exact h g n k o X κ hκ hB l leaf hleaf hWaist z hz hY k id Function.injective_id
    radius hRadius hFail

end WP.V5.Stage1.LeafGenerators
