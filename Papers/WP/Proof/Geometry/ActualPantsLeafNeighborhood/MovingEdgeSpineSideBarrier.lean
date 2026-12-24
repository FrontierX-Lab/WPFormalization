import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCoreBoundaryDescent
import Papers.WP.Proof.Geometry.CarrierMonodromy.SubgroupCover

/-! The physical old-waist side is a barrier for paths carried by the
original spine. Their monodromy stays in the actual refined root even
when the spine follows part of an old waist on that root's frontier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

universe u
open Set Filter Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Geometry.HyperbolicModel FiniteCut PrimitiveAxisBridge
open FiniteCut.MarkedCut FiniteCut.GlobalFactory WP.Geometry.HyperbolicGaussBonnet

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
  (I : Finset (Classes.Primitive Γ)) (hIF : I ⊆ F)
  (hSingle : ∀ (c : Classes.Primitive Γ) (hc : c ∈ I),
    Function.Injective (fun b : Bool => ((globalSideEquiv Γ F hs hd).symm (⟨c,hIF hc⟩,b)).1))
  (z : ℍ) (hz : z ∈ cutOpen Γ F)
  (K : Set (OrbitSurface Γ)) (hK : K ⊆ ambientComponentImage Γ F z ∪ cutTrace Γ I)

include hSingle hz hK in
private theorem fiber_stays_near_original_side (x : ℍ)
    (hx : x ∈ frontier (pieceDomain Γ F z)) (hxK : OrbitSurface.projection Γ x ∈ K) :
    ∃ V : Set ℍ, IsOpen V ∧ x ∈ V ∧ V ∩ (OrbitSurface.projection Γ ⁻¹' K) ⊆ pieceDomain Γ F z := by
  have hxCut := pieceDomain_frontier_subset_cut Γ F z hz hx
  have hxOld : OrbitSurface.projection Γ x ∈ cutTrace Γ I := (hK hxK).resolve_left
    (fun h => RegionCompletion.ambient_preimage_subset_cutOpen Γ F z h hxCut)
  obtain ⟨c,hc,hxc⟩ := hxOld
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := hxc
  obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Γ _ x).mp ht
  have hxL : x ∈ axisLift Γ c γ := (mem_axisLift Γ c γ x).mpr ⟨t,hγ⟩
  have hL := cut_lift_whole_frontier Γ F hs hd z hz c (hIF hc) γ x hxL hx
  have hzSide := original_signed_vertex_of_frontier_lift Γ F hs hd z hz c (hIF hc) γ hL
  obtain ⟨r,hr,hCut,hGerm⟩ := original_waist_two_sided_germ Γ F hs hd c (hIF hc) γ x hxL
  let V := klein ⁻¹' ball (klein x) r
  have hV : IsOpen V := isOpen_ball.preimage continuous_klein
  have hxV : x ∈ V := mem_ball_self hr
  have hxCl : x ∈ closure (cutComponent Γ F z) := (pieceDomain_closed Γ F z).frontier_subset hx
  obtain ⟨u,huV,hu⟩ := mem_closure_iff.mp hxCl V hV hxV
  have huCut := cutComponent_subset Γ F z hu
  have huSide := original_cutLiftSide_eq_of_component Γ F z hz c (hIF hc) γ u hu
  refine ⟨V,hV,hxV,?_⟩
  rintro w ⟨hwV,hwK⟩
  by_cases hwCut : w ∈ cutOpen Γ F
  · have hwRoot : OrbitSurface.projection Γ w ∈ ambientComponentImage Γ F z :=
      (hK hwK).resolve_right (fun ⟨d,hdI,hdTrace⟩ => hwCut ⟨d,hIF hdI,hdTrace⟩)
    have hwEq : factoryVertex Γ F w hwCut = factoryVertex Γ F z hz := by
      rw [factory_image_eq Γ F z hz] at hwRoot
      exact (componentImage_iff Γ F _ ⟨OrbitSurface.projection Γ w,hwCut⟩).mp hwRoot
    have hwFront := (hGerm w hwV hwCut).1
    have hwSide := original_signed_vertex_of_frontier_lift Γ F hs hd w hwCut c (hIF hc) γ hwFront
    have hSide : cutLiftSide Γ w c γ = cutLiftSide Γ z c γ :=
      hSingle c hc (hwSide.trans (hwEq.trans hzSide.symm))
    have huW := (hGerm w hwV hwCut).2 u huV huCut (huSide.trans hSide.symm)
    have he := (cutComponent_eq_of_mem Γ F w u huW).trans (cutComponent_eq_of_mem Γ F z u hu).symm
    exact subset_closure (he ▸ mem_cutComponent Γ F w hwCut)
  · have hwCut' : w ∈ upstairsCut Γ F := not_not.mp hwCut
    have hwL := (hCut w hwV).mp hwCut'
    exact (pieceDomain_closed Γ F z).frontier_subset (hL hwL)

include hSingle hz hK in
/-- A path carried by the real refined root and its singly incident marked
waists cannot leave the actual closed lift of that root. Both traversing
and contacting a retained old waist are allowed. -/
theorem old_waist_spine_joinedIn_stays_in_closed_cut {w : ℍ}
    (hPath : JoinedIn (OrbitSurface.projection Γ ⁻¹' K) z w) : w ∈ pieceDomain Γ F z := by
  let p := hPath.somePath
  let A := p ⁻¹' pieceDomain Γ F z
  have hAClosed : IsClosed A := (pieceDomain_closed Γ F z).preimage p.continuous
  have hAOpen : IsOpen A := isOpen_iff_mem_nhds.mpr (fun t ht => by
    by_cases hI : p t ∈ interior (pieceDomain Γ F z)
    · exact mem_of_superset ((isOpen_interior.preimage p.continuous).mem_nhds hI)
        (fun s hsI => show p s ∈ pieceDomain Γ F z from interior_subset hsI)
    · have hF : p t ∈ frontier (pieceDomain Γ F z) :=
        (mem_frontier_iff_notMem_interior (show p t ∈ pieceDomain Γ F z from ht)).mpr hI
      obtain ⟨V,hV,hTV,hVSub⟩ := fiber_stays_near_original_side Γ F hs hd I hIF hSingle z hz K hK
        (p t) hF (hPath.somePath_mem t)
      exact mem_of_superset ((hV.preimage p.continuous).mem_nhds hTV)
        (fun s hsV => hVSub ⟨hsV,hPath.somePath_mem s⟩))
  have h₀ : (0 : unitInterval) ∈ A := by
    change p 0 ∈ pieceDomain Γ F z
    rw [p.source]
    exact subset_closure (mem_cutComponent Γ F z hz)
  have hAll : A = univ := IsClopen.eq_univ ⟨hAClosed,hAOpen⟩ ⟨0,h₀⟩
  have h₁ : (1 : unitInterval) ∈ A := hAll.symm ▸ mem_univ _
  change p 1 ∈ pieceDomain Γ F z at h₁
  exact p.target ▸ h₁

section OriginalSurface

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Stage1.CarrierMonodromy

variable (S : QuotientSurface.{u}) (hc : S.domain = univ)
  (l : SL2Lift (sourceDeck S))

local instance movingSpineBarrierDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance movingSpineBarrierFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

/-- The image of the physical spine's fundamental group is contained in the
stabilizer of the actual refined root, also for portions on retained waists. -/
theorem original_spine_monodromy_le_actual_refined_piece
    (F : Finset (Classes.Primitive l.group))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d →
      Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (I : Finset (Classes.Primitive l.group)) (hIF : I ⊆ F)
    (hSingle : ∀ (c : Classes.Primitive l.group) (hcI : c ∈ I),
      Function.Injective (fun b : Bool => ((globalSideEquiv l.group F hs hd).symm (⟨c,hIF hcI⟩,b)).1))
    (z : ℍ) (hzCut : z ∈ cutOpen l.group F) (K : Set S.Point) (hz : S.project z ∈ K)
    (hK : (CoherentLift.sourceIsometry S hc l).symm '' K ⊆
      ambientComponentImage l.group F z ∪ cutTrace l.group I) :
    carrierSubgroup S hc l K z hz ≤ pieceGroup l.group F z := by
  rintro _ ⟨g,hg,rfl⟩
  have hPath := joinedIn_of_mem_carrierDeckGroup S hc l K z hz g hg
  have hPath' : JoinedIn
      (OrbitSurface.projection l.group ⁻¹' ((CoherentLift.sourceIsometry S hc l).symm '' K))
      z (g • z) := by
    refine ⟨hPath.somePath,fun t => ⟨S.project (hPath.somePath t),hPath.somePath_mem t,?_⟩⟩
    rw [← CoherentLift.sourceIsometry_projection S hc l (hPath.somePath t)]
    exact (CoherentLift.sourceIsometry S hc l).symm_apply_apply _
  have hC := old_waist_spine_joinedIn_stays_in_closed_cut l.group F hs hd I hIF hSingle
    z hzCut ((CoherentLift.sourceIsometry S hc l).symm '' K) hK hPath'
  have hOpen := (cutOpen_invariant l.group F g z).mpr hzCut
  have hInt : g • z ∈ interior (pieceDomain l.group F z) := by
    by_contra hNot
    exact hOpen (pieceDomain_frontier_subset_cut l.group F z hzCut
      ((mem_frontier_iff_notMem_interior hC).mpr hNot))
  rw [pieceDomain_interior_eq_component l.group F z hzCut] at hInt
  exact Subgroup.mem_map.mpr
    ⟨g,mem_pieceStabilizer_of_point l.group F z g z (mem_cutComponent l.group F z hzCut) hInt,rfl⟩

end OriginalSurface

end WP.V5.Stage1.LeafNeighborhood
