import Papers.WP.Proof.Geometry.ActualCoreBoundary.Wall
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence

/-! A complete convex-core boundary line touching an original retained
waist descends to the same whole signed edge of the actual cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge Axial
open WP.Geometry.HyperbolicGaussBonnet
open FiniteCut.MarkedCut FiniteCut.GlobalFactory WP.V5.Stage1.CoreBoundary

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))

/-- Read the actual signed incidence from any lift of the physical chamber,
using the same-boundary/sign comparison with the chosen catalogue lift. -/
theorem original_signed_vertex_of_frontier_lift
    (z : ℍ) (hz : z ∈ cutOpen Γ F) (c : Classes.Primitive Γ) (hc : c ∈ F) (γ : Γ)
    (hFront : axisLift Γ c γ ⊆ frontier (pieceDomain Γ F z)) :
    ((globalSideEquiv Γ F hs hd).symm (⟨c,hc⟩,cutLiftSide Γ z c γ)).1 = factoryVertex Γ F z hz := by
  let b := cutLiftSide Γ z c γ
  obtain ⟨v,d,hdFront,hdSide⟩ := exists_factory_signed_lift Γ F hs hd c hc b
  let q := lift Γ F v
  let i : BoundaryCutLift Γ F q := ⟨(⟨c,hc⟩,d),hdFront⟩
  let j := boundaryCutLiftComponent Γ F q i
  have hSig : globalSideEquiv Γ F hs hd ⟨v,j⟩ = (⟨c,hc⟩,b) := by
    rw [globalSideEquiv_forward,catalog_signature Γ F hs hd q (lift_mem Γ F v) i]
    exact Prod.ext rfl hdSide
  have hV : factoryVertex Γ F z hz = v := by
    have he := same_side_ambient_image Γ F hs hd z q hz (lift_mem Γ F v) c hc γ d hFront hdFront hdSide.symm
    apply (componentImage_iff Γ F v ⟨OrbitSurface.projection Γ z,hz⟩).mp
    change OrbitSurface.projection Γ z ∈ ambientComponentImage Γ F q
    rw [←he]
    exact ⟨z,mem_cutComponent Γ F z hz,rfl⟩
  have hPair : (globalSideEquiv Γ F hs hd).symm (⟨c,hc⟩,b) = ⟨v,j⟩ :=
    (globalSideEquiv Γ F hs hd).symm_apply_eq.mpr hSig.symm
  exact (congrArg Sigma.fst hPair).trans hV.symm

omit [DiscreteTopology Γ] in
theorem original_cutLiftSide_eq_of_component
    (z : ℍ) (hz : z ∈ cutOpen Γ F) (c : Classes.Primitive Γ) (hc : c ∈ F) (γ : Γ)
    (x : ℍ) (hx : x ∈ cutComponent Γ F z) : cutLiftSide Γ x c γ = cutLiftSide Γ z c γ := by
  apply decide_eq_decide.mpr
  have hSide := component_oriented_strict Γ F z hz c hc γ x hx
  by_cases h : boundaryAxisAffine (liftFrame Γ c γ) (klein z) < 0
  · exact iff_of_true (by simpa only [centerOrientedAffine,h,ite_true] using hSide) h
  · have hp : 0 < boundaryAxisAffine (liftFrame Γ c γ) (klein x) := by
      simpa only [centerOrientedAffine,h,ite_false,ContinuousAffineMap.neg_apply,neg_lt_zero] using hSide
    exact iff_of_false (not_lt_of_gt hp) h

/-- A complete new boundary line in the actual closed root which touches
an original waist is that very lift. Every interior point of the inner
core reads the same signed original incidence, including a coincident line. -/
theorem actual_core_line_touching_waist_descends_to_original_signed_side
    (z : ℍ) (hz : z ∈ cutOpen Γ F) (c : Classes.Primitive Γ) (hc : c ∈ F) (γ : Γ)
    (C : Set ℍ) (hC : IsClosed C) (hSub : C ⊆ pieceDomain Γ F z)
    (P : SL(2,ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C)
    (hTouch : (range (conjugateAxis P) ∩ axisLift Γ c γ).Nonempty) :
    range (conjugateAxis P) = axisLift Γ c γ ∧
      axisLift Γ c γ ⊆ frontier C ∧
      ∀ x ∈ interior C,
        cutLiftSide Γ x c γ = cutLiftSide Γ z c γ ∧
        ((globalSideEquiv Γ F hs hd).symm (⟨c,hc⟩,cutLiftSide Γ x c γ)).1 =
          factoryVertex Γ F z hz := by
  obtain ⟨y,hy,hLift⟩ := hTouch
  have hyD : y ∈ pieceDomain Γ F z := hSub (hC.frontier_subset (hP hy))
  have hyFront : y ∈ frontier (pieceDomain Γ F z) := by
    apply (mem_frontier_iff_notMem_interior hyD).mpr
    intro hi
    rw [pieceDomain_interior_eq_component Γ F z hz] at hi
    apply cutComponent_subset Γ F z hi
    exact ⟨c,hc,(projection_axisLift Γ c γ) ▸ mem_image_of_mem _ hLift⟩
  have hWall := cut_lift_whole_frontier Γ F hs hd z hz c hc γ y hLift hyFront
  let A : BoundaryWall (pieceDomain Γ F z) :=
    ⟨axisLift Γ c γ,liftFrame Γ c γ,(axisLift_eq_normalized Γ c γ).symm,hWall⟩
  have hzI : z ∈ interior (pieceDomain Γ F z) := by
    rw [pieceDomain_interior_eq_component Γ F z hz]
    exact mem_cutComponent Γ F z hz
  obtain ⟨t,ht⟩ := hy
  have he : range (conjugateAxis P) = axisLift Γ c γ :=
    geodesic_eq_wall_of_meet _ (pieceDomain_geodesicallyConvex Γ F z) z hzI A P
      (fun x hx => hSub (hC.frontier_subset (hP hx))) t (ht.symm ▸ hLift)
  refine ⟨he,he ▸ hP,fun x hx => ?_⟩
  have hxD := interior_mono hSub hx
  rw [pieceDomain_interior_eq_component Γ F z hz] at hxD
  have hxSide := original_cutLiftSide_eq_of_component Γ F z hz c hc γ x hxD
  exact ⟨hxSide,by rw [hxSide]; exact original_signed_vertex_of_frontier_lift Γ F hs hd z hz c hc γ hWall⟩

include hs hd in
/-- Near any point of one actual lifted waist, the two strict halves of
one window contain no other cut line. A point in either half has that
whole waist on its actual frontier, and points in the same strict half
are joined inside the original cut complement. -/
theorem original_waist_two_sided_germ
    (c : Classes.Primitive Γ) (hc : c ∈ F) (γ : Γ) (x : ℍ) (hx : x ∈ axisLift Γ c γ) :
    ∃ r : ℝ, 0 < r ∧
      (∀ y : ℍ, klein y ∈ ball (klein x) r →
        (y ∈ upstairsCut Γ F ↔ y ∈ axisLift Γ c γ)) ∧
      ∀ w : ℍ, klein w ∈ ball (klein x) r → ∀ _hw : w ∈ cutOpen Γ F,
        axisLift Γ c γ ⊆ frontier (pieceDomain Γ F w) ∧
        ∀ y : ℍ, klein y ∈ ball (klein x) r → y ∈ cutOpen Γ F →
          cutLiftSide Γ y c γ = cutLiftSide Γ w c γ → y ∈ cutComponent Γ F w := by
  obtain ⟨R,hR,hGerm⟩ := cut_line_neighborhood Γ F hs hd (axisLift Γ c γ) ⟨c,hc,γ,rfl⟩ x hx
  have hO := klein_chart_openEmbedding.isOpenMap (ball x R) isOpen_ball
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds ⟨x,mem_ball_self hR,rfl⟩)
  have hCut (y : ℍ) (hy : klein y ∈ ball (klein x) r) :
      y ∈ upstairsCut Γ F ↔ y ∈ axisLift Γ c γ := by
    obtain ⟨y',hy',he⟩ := hB hy
    have he' : y' = y := klein_injective he
    subst y'
    exact ⟨fun hyCut => (hGerm.subset ⟨hy',hyCut⟩).2,
      fun hyL => (hGerm.symm.subset ⟨hy',hyL⟩).2⟩
  refine ⟨r,hr,hCut,?_⟩
  intro w hwB hw
  let f₀ := boundaryAxisAffine (liftFrame Γ c γ)
  let f := centerOrientedAffine f₀ (klein w)
  let A := ball (klein x) r ∩ {a | f a < 0}
  have hxZero : f (klein x) = 0 := (centerOrientedAffine_zero _ _ _).mpr
    ((boundaryAxisAffine_zero_iff _ _).mpr ((axisLift_eq_normalized Γ c γ) ▸ hx))
  have hwA : klein w ∈ A := ⟨hwB,component_oriented_strict Γ F w hw c hc γ w (mem_cutComponent Γ F w hw)⟩
  have hARange : A ⊆ range klein := fun _ hy => image_subset_range _ _ (hB hy.1)
  have hConnected : IsPreconnected (klein ⁻¹' A) :=
    ((convex_ball _ _).inter ((convex_Iio (0:ℝ)).affine_preimage f.toAffineMap)).isPreconnected
      |>.preimage_of_isOpenMap klein_injective klein_chart_openEmbedding.isOpenMap hARange
  have hSub : klein ⁻¹' A ⊆ cutOpen Γ F := by
    intro p hp hP
    have hLine := (hCut p hp.1).mp hP
    have hZero : f (klein p) = 0 := (centerOrientedAffine_zero _ _ _).mpr
      ((boundaryAxisAffine_zero_iff _ _).mpr ((axisLift_eq_normalized Γ c γ) ▸ hLine))
    exact hp.2.ne hZero
  have hComp : klein ⁻¹' A ⊆ cutComponent Γ F w :=
    hConnected.subset_connectedComponentIn hwA hSub
  have hImage : A ⊆ klein '' cutComponent Γ F w := by
    intro p hp
    obtain ⟨y,hy⟩ := hARange hp
    have hyA : klein y ∈ A := by rwa [hy]
    exact ⟨y,hComp hyA,hy⟩
  have hxD : x ∈ pieceDomain Γ F w := by
    rw [pieceDomain_eq_preimage_klein_closure]
    exact closure_mono hImage (weak_halfball_subset_closure_strict f (klein w) (klein x) r
      hwA.1 hwA.2 ⟨mem_ball_self hr,hxZero.le⟩)
  have hxF : x ∈ frontier (pieceDomain Γ F w) := by
    apply (mem_frontier_iff_notMem_interior hxD).mpr
    intro hI
    rw [pieceDomain_interior_eq_component Γ F w hw] at hI
    exact cutComponent_subset Γ F w hI ((hCut x (mem_ball_self hr)).mpr hx)
  refine ⟨cut_lift_whole_frontier Γ F hs hd w hw c hc γ x hx hxF,?_⟩
  intro y hyB hy hSign
  have hNeg : f₀ (klein y) < 0 ↔ f₀ (klein w) < 0 := decide_eq_decide.mp hSign
  have hyNe : f₀ (klein y) ≠ 0 :=
    component_lineForm_ne_zero Γ F y c hc γ y (mem_cutComponent Γ F y hy)
  apply hComp
  refine ⟨hyB,?_⟩
  change f (klein y) < 0
  by_cases h : f₀ (klein w) < 0
  · simpa only [f,centerOrientedAffine,h,ite_true] using hNeg.mpr h
  · have hpos : 0 < f₀ (klein y) := lt_of_le_of_ne (le_of_not_gt (hNeg.not.mpr h)) hyNe.symm
    simpa only [f,centerOrientedAffine,h,ite_false,ContinuousAffineMap.neg_apply,neg_lt_zero] using hpos

end WP.V5.Stage1.LeafNeighborhood
