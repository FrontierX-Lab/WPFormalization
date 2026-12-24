import Papers.WP.Proof.Critical.PantsClusterSupportRefinement
import Papers.WP.Proof.Critical.OriginalIntersections.CutGeometry
import Papers.WP.Proof.Topology.PlanarRegions
import Papers.WP.Proof.External.BorderedGeodesicClassics
import Papers.WP.Proof.External.IntrinsicCompletionClassics
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.ActualLeaves

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w uT
open scoped Classical
namespace WP.V5.Stage1.AllPantsNeighborhood
open Set WP.RandomGeometry WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Stage1.CutNeighborhood
open WP.External.PantsCluster WP.Critical.PantsCluster WP.Critical.ShortConfiguration
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}

/-- Every genuine one-waist actual cut pants in the physical window is the
SAME completed physical component of the full catalogue cut. Topology recognition,
refinement, and completion are consumed on their actual records; equal ambient
shadows alone are never used as a metric identification. -/
theorem catalogue_covers_actual_one_cut_pants
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,uT} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    {g n k:ℕ}(hg:1≤g)(X:G.Moduli g n (fun _=>0))(d S:ℝ)
    (κ:Fin k→H.Primitive g n X)(o:T.Orbit g n k)(hκ:T.orbitMem o X κ)
    (leaf:Fin k→Fin (T.cut o).components)(hleaf:∀i,PantsLeafData (T.cut o) i (leaf i))
    (hEnum:∀γ:H.Primitive g n X,
      (H.length γ∈Icc d S ∧ ∃U:Finset (Fin n),H.planarSide γ=some U ∧ U.card=2)↔∃i,κ i=γ)
    (δ:H.Primitive g n X)(o0:T.Orbit g n 1)(h0:T.orbitMem o0 X (fun _:Fin 1=>δ))
    (c0:Fin (T.cut o0).components)
    (hp:HasPantsTopology ((Cuts.cut o0 X (fun _:Fin 1=>δ) h0).piece c0).model)
    (hWin:H.length δ∈Icc d S) :
    ∃i:Fin k,κ i=δ ∧
      Nonempty (SameImageCompletionData ((Cuts.cut o0 X (fun _:Fin 1=>δ) h0).piece c0)
        ((Cuts.cut o X κ hκ).piece (leaf i))) ∧
      ((Cuts.cut o0 X (fun _:Fin 1=>δ) h0).piece c0).point ''
          intrinsicInterior ((Cuts.cut o0 X (fun _:Fin 1=>δ) h0).piece c0).model=
        ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model ∧
      range ((Cuts.cut o0 X (fun _:Fin 1=>δ) h0).piece c0).point=
        range ((Cuts.cut o X κ hκ).piece (leaf i)).point := by
  let R0:=Cuts.cut o0 X (fun _:Fin 1=>δ) h0
  let R:=Cuts.cut o X κ hκ
  obtain ⟨U,hU,hUc⟩:=actual_one_edge_pants_component_planar hg R0 (Cuts.pantsType o0 X _ h0) c0 hp
  obtain ⟨i,hi⟩:=(hEnum δ).mp ⟨hWin,U,hU,hUc⟩
  have hInt: (intrinsicInterior (R0.piece c0).model).Nonempty:=WP.V5.Stage1.OriginalIntersections.cut_piece_intrinsicInterior_nonempty R0 c0
  have hNe:((R0.piece c0).point '' intrinsicInterior (R0.piece c0).model).Nonempty:=hInt.image _
  obtain ⟨BC,hLS,hPP⟩:=WP.Geometry.Classical.bordered_geodesic_classics
    (R0.piece c0).model (R0.piece c0).boundary hInt
  let LS:=Classical.choice hLS
  let PP:=Classical.choice hPP
  obtain ⟨c1,hImage,_hUnique⟩:=actual_pants_support_same_image_after_disjoint_refinement A T AC R0 c0 hp
    BC LS WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics PP
    (Cuts.region o0 X _ h0 c0) R i hi hNe
  obtain ⟨e⟩:=(Cuts.cut_completion o0 X _ h0 c0 o κ hκ).completion c1 hImage
  have hp1:HasPantsTopology (R.piece c1).model:=(sameImageCompletion_hasPantsTopology_iff e).mp hp
  obtain ⟨j,hj⟩:=actual_pants_component_is_leaf A T AC R (Cuts.pantsType o X κ hκ)
    hg leaf hleaf i c1 hp1
  have hImage':(R0.piece c0).point '' intrinsicInterior (R0.piece c0).model=
      (R.piece (leaf j)).point '' intrinsicInterior (R.piece (leaf j)).model:=by
    exact hImage.trans (congrArg (fun c=>(R.piece c).point '' intrinsicInterior (R.piece c).model) hj)
  have hf0:=actual_one_cut_pants_frontier A T R0 c0 hp (Cuts.region o0 X _ h0 c0)
  have hf1:frontier ((R.piece (leaf j)).point '' intrinsicInterior (R.piece (leaf j)).model)=
      (A.model g n X).curves.trace (A.primitiveEquiv g n X (κ j)):=by
    rw [←intrinsic_boundary_image_eq_frontier (R.piece (leaf j)) (Cuts.region o X κ hκ (leaf j))]
    exact CutNeighborhood.actual_leaf_boundary_image_eq_waist A T AC Cuts o X κ hκ leaf hleaf j
  have hTrace:(A.model g n X).curves.trace (A.primitiveEquiv g n X δ)=
      (A.model g n X).curves.trace (A.primitiveEquiv g n X (κ j)):=
    hf0.symm.trans ((congrArg frontier hImage').trans hf1)
  have hji:j=i:=by
    by_contra hne
    have hD:Disjoint ((A.model g n X).curves.trace (A.primitiveEquiv g n X (κ j)))
        ((A.model g n X).curves.trace (A.primitiveEquiv g n X δ)):=by
      rw [←hi]
      exact (AC.disjoint_iff g n X _ _ ((T.orbit_injective o X κ hκ).ne hne)).mp
        (T.orbit_disjoint o X κ hκ j i hne)
    obtain ⟨p,hpδ⟩:=WP.Critical.PantsCluster.primitive_trace_nonempty (A.model g n X) (A.primitiveEquiv g n X δ)
    exact Set.disjoint_left.mp hD (hTrace ▸ hpδ) hpδ
  subst j
  refine ⟨i,hi,?_,hImage',?_⟩
  · rw [←hj]
    exact ⟨e⟩
  · rw [intrinsic_point_range_eq_closure_interior (R0.piece c0) (Cuts.region o0 X _ h0 c0),
      intrinsic_point_range_eq_closure_interior (R.piece (leaf i)) (Cuts.region o X κ hκ (leaf i)),hImage']

/-- Every actual geodesic pants WITH its ordinary region/boundary companions
is covered by the same full waist catalogue and the SAME completed component.
No one-cut presentation, nonempty interior, pants tags or enumeration is assumed. -/
theorem catalogue_covers_actual_geodesic_pants
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,uT} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    {g n k:ℕ}(hg:1≤g)(X:G.Moduli g n (fun _=>0))(d S:ℝ)
    (κ:Fin k→H.Primitive g n X)(o:T.Orbit g n k)(hκ:T.orbitMem o X κ)
    (leaf:Fin k→Fin (T.cut o).components)(hleaf:∀i,PantsLeafData (T.cut o) i (leaf i))
    (hEnum:∀γ:H.Primitive g n X,
      (H.length γ∈Icc d S ∧ ∃U:Finset (Fin n),H.planarSide γ=some U ∧ U.card=2)↔∃i,κ i=γ)
    (Q:IntrinsicPiece (A.model g n X))
    (QD:WP.External.ShortIntrinsicRegionGeometry.IntrinsicRegionData (A.model g n X) Q)
    (QB:WP.External.ShortIntrinsicBoundaryGeometry.IntrinsicBoundaryData (A.model g n X) Q)
    (hp:HasPantsTopology Q.model)
    (hWin:∀j,Q.model.curves.length (Q.boundary.curve j)∈Icc d S) :
    ∃i:Fin k,
      (∀j,Q.primitiveProjection (Q.boundary.curve j)=A.primitiveEquiv g n X (κ i)) ∧
      Nonempty (SameImageCompletionData Q ((Cuts.cut o X κ hκ).piece (leaf i))) ∧
      Q.point '' intrinsicInterior Q.model=
        ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model ∧
      range Q.point=range ((Cuts.cut o X κ hκ).piece (leaf i)).point := by
  classical
  have hb:Q.model.boundaries=1:=actual_pants_boundaries_eq_one Q.model hp Q.boundary
  let j:Fin Q.model.boundaries:=⟨0,by omega⟩
  let δ:H.Primitive g n X:=(A.primitiveEquiv g n X).symm (Q.primitiveProjection (Q.boundary.curve j))
  have hδ:A.primitiveEquiv g n X δ=Q.primitiveProjection (Q.boundary.curve j):=
    (A.primitiveEquiv g n X).apply_symm_apply _
  have hInt:(intrinsicInterior Q.model).Nonempty:=by
    obtain ⟨e,he⟩:=hp
    let z:TwicePuncturedDisk:=⟨0,by norm_num⟩
    refine ⟨e.symm z,?_⟩
    rw [intrinsic_interior_eq_compl_boundary]
    intro hB
    have hn:=(he _).mp hB
    rw [e.apply_symm_apply] at hn
    norm_num [z] at hn
  have hNe:(Q.point '' intrinsicInterior Q.model).Nonempty:=hInt.image Q.point
  have hs:H.simple δ:=(AC.simple_iff g n X δ).mpr (hδ.symm ▸ Q.boundary_simple j)
  obtain ⟨o0,h0,_⟩:=T.orbit_partition X (fun _:Fin 1=>δ)
    (fun _ _ _=>Subsingleton.elim _ _) (fun _=>hs)
    (fun a b hab=>(hab (Subsingleton.elim _ _)).elim)
  let R0:=Cuts.cut o0 X (fun _:Fin 1=>δ) h0
  have hf:frontier (Q.point '' intrinsicInterior Q.model)=
      (A.model g n X).curves.trace (A.primitiveEquiv g n X δ):=by
    rw [hδ]
    exact intrinsic_single_boundary_frontier Q QD hb j
  have hAvoid:Q.point '' intrinsicInterior Q.model⊆cutComplement A (fun _:Fin 1=>δ):=by
    intro p hpQ a hpa
    have hpF:p∈frontier (Q.point '' intrinsicInterior Q.model):=hf.symm ▸ hpa
    exact hpF.2 (Q.image_open.interior_eq.symm ▸ hpQ)
  obtain ⟨c0,hQ0,_⟩:=open_region_eq_actual_cut_piece R0 _ Q.image_open Q.image_connected hNe hAvoid (by
    intro p hpF
    exact Set.mem_iUnion.mpr ⟨0,hf ▸ hpF⟩)
  obtain ⟨e0⟩:=WP.Geometry.Classical.same_image_intrinsic_completion (A.model g n X)
    (AC.complete_domain g n X) Q (R0.piece c0) QD QB
    (Cuts.region o0 X _ h0 c0) (Cuts.boundary o0 X _ h0 c0) hInt hQ0
  have hp0:HasPantsTopology (R0.piece c0).model:=(sameImageCompletion_hasPantsTopology_iff e0).mp hp
  have hLength:H.length δ=Q.model.curves.length (Q.boundary.curve j):=by
    rw [←A.length_eq g n X δ,hδ,Q.length_preserved]
  obtain ⟨i,hi,_e,h0i,_hRange0⟩:=catalogue_covers_actual_one_cut_pants A T AC Cuts hg X d S
    κ o hκ leaf hleaf hEnum δ o0 h0 c0 hp0 (hLength.symm ▸ hWin j)
  have hQi:Q.point '' intrinsicInterior Q.model=
      ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model:=
    hQ0.trans h0i
  refine ⟨i,?_,?_,hQi,?_⟩
  · intro a
    have haj:a=j:=by apply Fin.ext;have:=a.isLt;have:=j.isLt;omega
    rw [haj,hi,hδ]
  · exact WP.Geometry.Classical.same_image_intrinsic_completion (A.model g n X)
      (AC.complete_domain g n X) Q ((Cuts.cut o X κ hκ).piece (leaf i)) QD QB
      (Cuts.region o X κ hκ (leaf i)) (Cuts.boundary o X κ hκ (leaf i)) hInt hQi
  · rw [intrinsic_point_range_eq_closure_interior Q QD,
      intrinsic_point_range_eq_closure_interior ((Cuts.cut o X κ hκ).piece (leaf i))
        (Cuts.region o X κ hκ (leaf i)),hQi]

end WP.V5.Stage1.AllPantsNeighborhood
