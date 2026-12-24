import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualLiftedJordanDisk
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.CoverComponentProjection
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.CompactExteriorProjection
import Papers.WP.Proof.Geometry.ActualRelativeExterior.Closure

/-! The compact upstairs component descends through the original deck
projection to the exact attached disk case in the original quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.SubsurfaceCandidate WP.V5.Stage1.RelativeIncidence
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet

/-- An original frontier circle admitting a closed lift is the entire
attachment of an actual complementary closed disk in the quotient. -/
theorem actual_frontier_with_closed_lift_bounds_relativeDisk
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hNC : ¬ IsCyclic Γ)
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C) (hConv : GeodesicallyConvex C)
    (U : Set (Space Γ C)) [PathConnectedSpace U] (hU : closure (interior U) = U)
    (hIn : U ⊆ surfaceInterior Γ C) (x : U)
    (hπ : Surjective (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(U,Space Γ C)) x))
    {k : ℕ} (e : (Fin k × LoopCircle) ≃ₜ frontier U) (i : Fin k)
    (f : C(LoopCircle,ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (f t) = (e (i,t)).val.val) :
    ∃ p ∈ Uᶜ, RelativeDisk (connectedComponentIn Uᶜ p) (indexedCircle e i) := by
  let π := OrbitSurface.projection Γ
  let W := π ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)
  obtain ⟨z,hz,hDisk,hK,_,hDomain⟩ :=
    actual_lifted_frontier_circle_cuts_off_disk Γ hNC C hInv hClosed hConv U hU hIn x hπ e i f hF
  let V := connectedComponentIn Wᶜ z
  have hV : V ⊆ Wᶜ := connectedComponentIn_subset _ _
  have hzV : z ∈ V := mem_connectedComponentIn hz
  have hUCl : IsClosed U := hU ▸ isClosed_closure
  have hWV : Invariant Γ W := by
    intro g w hw
    change OrbitSurface.projection Γ (g • w) ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) '' U
    rw [OrbitSurface.projection_smul]
    exact hw
  have hAttachment : closure V \ V = range f := relativeDisk_attachment hDisk
  have hAttachW : closure V \ V ⊆ W := by
    rw [hAttachment]
    rintro _ ⟨t,rfl⟩
    exact ⟨(e (i,t)).val,hUCl.frontier_subset (e (i,t)).property,(hF t).symm⟩
  have hAttachInj : InjOn π (closure V \ V) := by
    rw [hAttachment]
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ he
    have he' : (e (i,s)).val.val = (e (i,t)).val.val := (hF s).symm.trans (he.trans (hF t))
    have hs : s = t := congrArg Prod.snd (e.injective (Subtype.ext (Subtype.ext he')))
    rw [hs]
  have hInj := projection_injOn_compact_exterior_closure Γ W hWV z hz V rfl hK hAttachW hAttachInj
  let q := restrictedProjection Γ C
  let zC : C := ⟨z,hDomain (subset_closure hzV)⟩
  let p := q zC
  let D := connectedComponentIn Uᶜ p
  have hW (a : C) : a.val ∈ W ↔ q a ∈ U := by
    constructor
    · rintro ⟨b,hb,he⟩
      exact (Subtype.ext he : b = q a) ▸ hb
    · intro ha
      exact ⟨q a,ha,rfl⟩
  have hp : p ∈ Uᶜ := fun hm => hz ((hW zC).mpr hm)
  let VC : Set C := Subtype.val ⁻¹' V
  have hVC : (Subtype.val : C → ℍ) '' VC = V := by
    rw [Subtype.image_preimage_val,inter_eq_right.mpr (subset_closure.trans hDomain)]
  have hComp : VC = connectedComponentIn (q ⁻¹' Uᶜ) zC := by
    apply le_antisymm
    · have hPre : IsPreconnected VC := IsInducing.subtypeVal.isPreconnected_image.mp
        (hVC.symm ▸ isPreconnected_connectedComponentIn)
      exact hPre.subset_connectedComponentIn hzV (fun _ ha => (hW _).not.mp (hV ha))
    · have hCW : IsPreconnected (Subtype.val '' connectedComponentIn (q ⁻¹' Uᶜ) zC) :=
        isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
      have hImgW : (Subtype.val : C → ℍ) '' connectedComponentIn (q ⁻¹' Uᶜ) zC ⊆ Wᶜ := by
        rintro _ ⟨a,ha,rfl⟩
        exact (hW a).not.mpr (connectedComponentIn_subset _ _ ha)
      have hzIm := mem_image_of_mem (Subtype.val : C → ℍ)
        (mem_connectedComponentIn (show zC ∈ q ⁻¹' Uᶜ from hp))
      intro a ha
      exact hCW.subset_connectedComponentIn hzIm hImgW (mem_image_of_mem _ ha)
  have hq := restrictedProjection_openQuotient Γ C hInv
  let : LocallyPathConnectedSpace (klein '' C) := (convex_klein_image C hConv).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace C :=
    (klein_chart_openEmbedding.isEmbedding.homeomorphImage C).symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (Space Γ C) := hq.isQuotientMap.locallyPathConnectedSpace
  let : MulAction Γ C := CorePI1.domainAction Γ C hInv
  have hCover := (CorePI1.restrictedProjection_quotientCovering Γ C hInv).isCoveringMap
  have hQVC : q '' VC = D := by
    rw [hComp]
    exact covering_image_connectedComponentIn_eq hCover Uᶜ hUCl.isOpen_compl zC hp
  have hClVC : closure VC = (Subtype.val : C → ℍ) ⁻¹' closure V := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,hVC]
  let incl : closure V → C := fun a => ⟨a.val,hDomain a.property⟩
  have hIncl : Continuous incl := continuous_subtype_val.subtype_mk _
  have hInclRange : range incl = closure VC := by
    rw [hClVC]
    ext a
    constructor
    · rintro ⟨b,rfl⟩
      exact b.property
    · intro ha
      exact ⟨⟨a.val,ha⟩,Subtype.ext rfl⟩
  let P : closure V → Space Γ C := q ∘ incl
  have hP : Continuous P := hq.continuous.comp hIncl
  have hPInj : Injective P := by
    intro a b he
    exact Subtype.ext (hInj a.property b.property (congrArg Subtype.val he))
  have hRange : range P = closure D := by
    have hr : range P = q '' closure VC := by
      change range (q ∘ incl) = _
      rw [range_comp,hInclRange]
    apply le_antisymm
    · rw [hr,← hQVC]
      exact image_closure_subset_closure_image hq.continuous
    · let : CompactSpace (closure V) := isCompact_iff_compactSpace.mp hK
      apply closure_minimal _ (isCompact_range hP).isClosed
      rw [hr,← hQVC]
      exact image_mono subset_closure
  let Pe : closure V → closure D := fun a => ⟨P a,hRange ▸ mem_range_self a⟩
  have hPe : Bijective Pe := by
    refine ⟨fun _ _ he => hPInj (congrArg Subtype.val he),?_⟩
    intro b
    have hb : b.val ∈ range P := hRange.symm ▸ b.property
    obtain ⟨a,ha⟩ := hb
    exact ⟨a,Subtype.ext ha⟩
  let : CompactSpace (closure V) := isCompact_iff_compactSpace.mp hK
  let H := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Pe hPe) (hP.subtype_mk _)
  obtain ⟨E,hE,hB⟩ := hDisk
  refine ⟨p,hp, E.trans H,?_,?_⟩
  · change (q ∘ (incl ∘ E)) '' {z | dist z.val 0 < 1} = D
    rw [← hQVC, image_comp q (incl ∘ E)]
    apply congrArg (fun S : Set C => q '' S)
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      change (E b).val ∈ V
      exact (le_of_eq hE) ⟨b,hb,rfl⟩
    · intro ha
      have haV : a.val ∈ V := ha
      obtain ⟨b,hb,he⟩ := (le_of_eq hE.symm) haV
      exact ⟨b,hb,Subtype.ext he⟩
  · change (P ∘ E) '' _ = indexedCircle e i
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      have hbR : (E b).val ∈ range f := by rw [← hB]; exact ⟨b,hb,rfl⟩
      obtain ⟨t,ht⟩ := hbR
      refine ⟨t,Subtype.ext ?_⟩
      change (e (i,t)).val.val = OrbitSurface.projection Γ (E b).val
      exact (hF t).symm.trans (congrArg π ht)
    · rintro ⟨t,rfl⟩
      have ht : f t ∈ range f := mem_range_self t
      rw [← hB] at ht
      obtain ⟨b,hb,he⟩ := ht
      refine ⟨b,hb,Subtype.ext ?_⟩
      change π (E b).val = (e (i,t)).val.val
      exact (congrArg π he).trans (hF t)

end WP.V5.Stage1.SupportRelativeCandidate
