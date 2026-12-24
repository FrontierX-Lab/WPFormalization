import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualFrontierLiftCatalogue
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualCyclicPhysicalAnnulus
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.PeriodicExteriorPhysicalBoundary
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualPeriodicExteriorCuspDownstairs
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.PhysicalFrontierIndex
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ProjectedExteriorModels
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.RelativeModelsClosedEmbedding

/-! Full original relative exterior classification for compact
subsurfaces of the same actual convex Fuchsian quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise unitInterval

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
open WP.V5.Stage1.SubsurfaceCandidate WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.Classification

private theorem relative_annulus_region_preconnected {X : Type} [TopologicalSpace X]
    {V A B : Set X} (h : RelativeBoundaryAnnulus V A B) : IsPreconnected V := by
  obtain ⟨e,he,_,_⟩ := h
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let : PathConnectedSpace LoopCircle :=
    (show Surjective (Quot.mk loopCircleEndpoint) from Quot.exists_rep).pathConnectedSpace continuous_quot_mk
  have hS : {z : LoopCircle × I | 0 < z.2.val} = univ ×ˢ Ioi (0 : I) := by ext a; simp
  rw [←he,hS]
  exact (isPreconnected_univ.prod isPreconnected_Ioi).image _
    (continuous_subtype_val.comp e.continuous).continuousOn

set_option maxHeartbeats 3000000 in
/-- The independently reviewed original exterior statement follows from
the exact compact or periodic lift of every original indexed frontier. -/
theorem actual_compact_subsurface_relative_exterior : GenericRelativeExteriorTarget := by
  intro Γ _ _ _hFG hNC C hCInv hClosed hConv hInt hGeo _hArea hPhysical b eQ U hCompact hU hIn _ k eU x hπ p hp
  let π := OrbitSurface.projection Γ
  let Q := imageDomain Γ C
  let j : Space Γ C → OrbitSurface Γ := Subtype.val
  let K := j '' U
  let W := π ⁻¹' K
  have hK : IsClosed K := (hCompact.image continuous_subtype_val).isClosed
  have hWInv : Invariant Γ W := by
    intro g y hy
    change OrbitSurface.projection Γ (g • y) ∈ K
    rwa [OrbitSurface.projection_smul]
  have hFrontK : frontier K = j '' frontier U :=
    frontier_image_of_closed_interior_carrier (imageDomain_closed Γ C hCInv hClosed) U hIn
  have hFrontW : frontier W = π ⁻¹' frontier K := by
    exact ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.preimage_frontier_eq_frontier_preimage
      (OrbitSurface.continuous_projection Γ) K).symm
  have hpK : j p ∈ Kᶜ := by
    rintro ⟨q,hq,he⟩
    exact hp ((Subtype.ext he : q = p) ▸ hq)
  choose Z hZ L hAtt hTrace hNear hCases using
    (fun i => actual_indexed_frontier_has_exterior_lift_with_disk_injectivity Γ hNC C hCInv hClosed
      hConv U hU hIn x hπ eU i)
  have hCat : frontier K ⊆ ⋃ i, π '' L i := by
    rw [hFrontK]
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨⟨i,t⟩,ht⟩ := eU.surjective ⟨a,ha⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    rw [hTrace i]
    exact ⟨a,⟨t,congrArg Subtype.val ht⟩,rfl⟩
  obtain ⟨i,hImage⟩ := actual_ambient_exterior_component_has_catalogue_label Γ K hK
    ⟨j x.val,mem_image_of_mem j x.property⟩ Z hZ L hCat hNear (j p) hpK
  refine ⟨i,?_⟩
  let z := Z i
  let V := connectedComponentIn Wᶜ z
  let T := L i
  let A := indexedCircle eU i
  let D := connectedComponentIn Uᶜ p
  have hVConn : IsConnected V := isConnected_connectedComponentIn_iff.mpr (hZ i)
  have hAttV : closure V \ V = T := hAtt i
  have hπT : π '' T = j '' A := hTrace i
  have hAF : A ⊆ frontier U := by rintro _ ⟨t,rfl⟩; exact (eU (i,t)).property
  have hUCl : IsClosed U := hCompact.isClosed
  have hAW : A ⊆ U := hAF.trans hUCl.frontier_subset
  have hTW : T ⊆ W := by
    intro a ha
    change π a ∈ K
    have hMem : π a ∈ j '' A := hπT ▸ mem_image_of_mem π ha
    exact image_mono hAW hMem
  have hTF : T ⊆ frontier W := by
    rw [hFrontW,hFrontK]
    intro a ha
    have hMem : π a ∈ j '' A := hπT ▸ mem_image_of_mem π ha
    exact image_mono hAF hMem
  have hTC : T ⊆ interior C := by
    intro a ha
    have hMem : π a ∈ j '' A := hπT ▸ mem_image_of_mem π ha
    have hOC : π a ∈ interior Q := by
      obtain ⟨u,hu,he⟩ := hMem
      exact he ▸ (hIn (hAW hu))
    exact preimage_interior Γ C hCInv ▸ (show a ∈ π ⁻¹' interior Q from hOC)
  have hLoc : ∀ a ∈ frontier W, ∃ z' ∈ Wᶜ, ∃ O : Set ℍ, IsOpen O ∧ a ∈ O ∧
      O \ W ⊆ connectedComponentIn Wᶜ z' :=
    actual_full_lift_frontier_locally_adjacent Γ hNC C hCInv hClosed hConv U hU hIn x hπ eU
  have hClip : π '' (V ∩ C) = connectedComponentIn Kᶜ (j p) ∩ Q := by
    change π '' (V ∩ C) = _
    rw [←hImage]
    apply le_antisymm (image_inter_subset _ _ _) _
    rintro a ⟨⟨v,hv,rfl⟩,ha⟩
    have ha' : v ∈ π ⁻¹' Q := ha
    exact ⟨v,⟨hv,preimage_imageDomain Γ C hCInv ▸ ha'⟩,rfl⟩
  have hD (h : IsPreconnected (π '' (V ∩ C))) : j '' D = π '' (V ∩ C) :=
    (actual_projected_clipped_component_eq Γ C U p hp (hClip ▸ h)).trans hClip.symm
  have hEmb : IsClosedEmbedding j := (imageDomain_closed Γ C hCInv hClosed).isClosedEmbedding_subtypeVal
  rcases hCases i with ⟨hDisk,hComp,hVC,hInj⟩ | ⟨F,γ,hEnd,hγ,hF,hLine,hOpen,hStab⟩
  · left
    have hVC' : V ∩ C = V := inter_eq_left.mpr (subset_closure.trans hVC)
    have hPre : IsPreconnected (π '' V) :=
      hVConn.isPreconnected.image π (OrbitSurface.continuous_projection Γ).continuousOn
    have hFor := actual_compact_exterior_disk_projects Γ W hWInv z (hZ i) V rfl T hDisk hComp hTW hInj
    have hD' := hD (hVC'.symm ▸ hPre)
    rw [hVC'] at hD'
    exact relativeDisk_of_closedEmbedding_image hEmb D A (hD'.symm ▸ hπT ▸ hFor)
  · let jC : C(Space Γ C,OrbitSurface Γ) := ⟨Subtype.val,continuous_subtype_val⟩
    let f := mapLoop jC (boundaryCircleLoop eU i)
    have hf : f.Simple := by
      intro s hs t ht he
      have hEq : (eU (i,Quot.mk loopCircleEndpoint s)).val.val =
          (eU (i,Quot.mk loopCircleEndpoint t)).val.val := he
      exact loopCircle_mk_injOn hs ht (congrArg Prod.snd (eU.injective (Subtype.ext (Subtype.ext hEq))))
    have hF' : ∀ t, π (F t) = f.map t := hF
    have hL : closure V \ V = range (FreeLoops.wholeLift Γ F γ hEnd) := hAttV.trans hLine
    have hLIn : range (FreeLoops.wholeLift Γ F γ hEnd) ⊆ interior C := hLine ▸ hTC
    have hLFront : range (FreeLoops.wholeLift Γ F γ hEnd) ⊆ frontier W := hLine ▸ hTF
    by_cases hP : (frontier C ∩ V).Nonempty
    · right
      left
      obtain ⟨a,haC,haV⟩ := hP
      have hWI : W ⊆ interior C := by
        intro a ha
        apply (preimage_interior Γ C hCInv).subset
        obtain ⟨u,hu,he⟩ := ha
        change π a ∈ interior Q
        exact he ▸ (show j u ∈ interior Q from hIn hu)
      obtain ⟨hHyp,_,hAxis⟩ := actual_periodic_exterior_physical_axis Γ C hCInv hClosed hGeo
        hPhysical K hWI z (hZ i) γ hStab a haV haC
      have hAxisEq : frontier C ∩ V = range (hyperbolicAxis γ hHyp) := by
        apply le_antisymm _ (hAxis.trans (by rw [inter_comm]))
        intro c hc
        obtain ⟨hHyp',hc',_⟩ := actual_periodic_exterior_physical_axis Γ C hCInv hClosed hGeo
          hPhysical K hWI z (hZ i) γ hStab c hc.2 hc.1
        exact hc'
      let H := Subgroup.zpowers (γ : SL(2, ℝ))
      let hH : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
      have hVInv : Invariant H V := by
        intro g w hw
        let δ : Γ := ⟨g.val,hH g.property⟩
        have hδ : δ ∈ Subgroup.zpowers γ := by
          obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
          exact Subgroup.mem_zpowers_iff.mpr ⟨n,Subtype.ext hn⟩
        have hδV : δ ∈ MulAction.stabilizer Γ V := hStab.symm ▸ hδ
        exact (MulAction.mem_stabilizer_iff.mp hδV) ▸ (show g • w ∈ δ • V from ⟨w,hw,rfl⟩)
      obtain ⟨o,ho⟩ := hInt
      have hModel := actual_cyclic_physical_exterior_is_relativeBoundaryAnnulus Γ C hCInv hClosed hConv o ho
        f hf F γ hγ hHyp hEnd hF' V hOpen hVConn hVInv hL hLIn hAxisEq
      have hLine' : T = range (FreeLoops.wholeLift Γ F γ hEnd) := hLine
      have hFib : ∀ a ∈ T, ∀ b ∈ T, π a = π b → OrbitSurface.projection H a = OrbitSurface.projection H b := by
        rw [hLine']
        exact actual_periodic_frontier_fibres_are_cyclic Γ f hf F γ hEnd hF'
      obtain ⟨E,hE⟩ := actual_clipped_periodic_exterior_closure_descends Γ C hCInv hClosed K hK z
        (hZ i) γ V rfl hOpen hStab T hAttV hTC hTF hLoc hFib
      have hAnn := actual_clipped_relativeBoundaryAnnulus_projects Γ γ (V ∩ C) _ _ hModel E hE
      have hPFront : range (hyperbolicAxis γ hHyp) ⊆ frontier C := hAxis.trans inter_subset_right
      obtain ⟨t,ht⟩ := actual_physical_axis_projects_to_indexed_circle Γ C hCInv hClosed hGeo eQ
        (conjugator γ hHyp) hPFront
      have hTrace' : π '' range (FreeLoops.wholeLift Γ F γ hEnd) = j '' A := hLine ▸ hπT
      have hBTrace : π '' range (hyperbolicAxis γ hHyp) = j '' indexedCircle eQ t := ht
      have hD' := hD (relative_annulus_region_preconnected hAnn)
      refine ⟨t,relativeBoundaryAnnulus_of_closedEmbedding_image hEmb D A (indexedCircle eQ t) ?_⟩
      rw [hD',←hTrace',←hBTrace]
      exact hAnn
    · right
      right
      have hFree : Disjoint V (frontier C) := disjoint_left.mpr fun a ha hC => hP ⟨a,hC,ha⟩
      have hAnc : (closure V ∩ interior C).Nonempty := by
        have hHit : (range (FreeLoops.wholeLift Γ F γ hEnd)).Nonempty := range_nonempty _
        obtain ⟨a,ha⟩ := hHit
        have haAtt : a ∈ closure V \ V := hL.symm ▸ ha
        exact ⟨a,haAtt.1,hLIn ha⟩
      have hInto := actual_periodic_exterior_inside_of_no_physical C V hClosed hVConn.isPreconnected hAnc hFree
      have hVC : closure V ⊆ C := closure_minimal (hInto.trans interior_subset) hClosed
      have hModel := actual_periodic_relativeCusp_downstairs Γ C hCInv K hK z (hZ i) f hf F γ hγ hEnd
        hF' V rfl hOpen hStab hVC hL hLFront hLoc
      have hD' := hD ((inter_eq_left.mpr (hInto.trans interior_subset)).symm ▸
        hVConn.isPreconnected.image π (OrbitSurface.continuous_projection Γ).continuousOn)
      rw [inter_eq_left.mpr (hInto.trans interior_subset)] at hD'
      refine relativeCusp_of_closedEmbedding_image hEmb D A ?_
      have hTModel : π '' range (FreeLoops.wholeLift Γ F γ hEnd) = j '' A := hLine ▸ hπT
      rw [hD',←hTModel]
      exact hModel

end WP.V5.Stage1.SupportRelativeCandidate
