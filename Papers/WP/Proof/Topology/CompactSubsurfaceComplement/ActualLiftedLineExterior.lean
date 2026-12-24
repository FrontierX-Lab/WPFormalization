import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualAmbientFullLift
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.LiftedOpenFrontier
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.PlanarLineExterior
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates
import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding

/-! The literal periodic lift of an essential original frontier label
cuts out a complete actual exterior. Its exact stabilizer is generated
by the original once-traversed monodromy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.SubsurfaceCandidate WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.FreeLoops WP.Topology.PeriodicPathLift

/-- The real universal cover of the literal endpoint-quotient circle. -/
def relativeFrontierRealParameter (t : ℝ) : LoopCircle :=
  loopCircleHomeomorphAddCircle.symm (t : AddCircle (1 : ℝ))

/-- Reduction to the same fractional interval parameter used in the
actual lift's definition. -/
theorem relativeFrontierRealParameter_fraction (t : ℝ) :
    relativeFrontierRealParameter t = Quot.mk loopCircleEndpoint (fractionParameter t) := by
  apply loopCircleHomeomorphAddCircle.injective
  rw [relativeFrontierRealParameter,Homeomorph.apply_symm_apply,loopCircleHomeomorphAddCircle_mk]
  change (t : AddCircle (1 : ℝ)) = ((t - (Int.floor t : ℝ) : ℝ) : AddCircle (1 : ℝ))
  have hz : (((Int.floor t : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
    rw [← zsmul_one,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero]
  rw [AddCircle.coe_sub,hz,sub_zero]

/-- The exterior of the literal essential frontier line is a full
ambient component, with its literal closure attachment and exact
stabilizer in the original deck group. -/
theorem actual_lifted_frontier_line_cuts_off_cyclic_exterior
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C) (hConv : GeodesicallyConvex C)
    (U : Set (Space Γ C)) [PathConnectedSpace U] (hU : closure (interior U) = U)
    (hIn : U ⊆ surfaceInterior Γ C) (x : U)
    (hπ : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Space Γ C)) x))
    {k : ℕ} (e : (Fin k × LoopCircle) ≃ₜ frontier U) (i : Fin k)
    (F : C(unitInterval, ℍ)) (γ : Γ) (hγ : γ ≠ 1)
    (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = (e (i, Quot.mk loopCircleEndpoint t)).val.val) :
    let W := OrbitSurface.projection Γ ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)
    ∃ z ∈ Wᶜ, let V := connectedComponentIn Wᶜ z
      closure V \ V = range (wholeLift Γ F γ hEnd) ∧ IsOpen V ∧
        MulAction.stabilizer Γ V = Subgroup.zpowers γ ∧
        ∀ p ∈ range (wholeLift Γ F γ hEnd), ∃ O : Set ℍ, IsOpen O ∧ p ∈ O ∧ O \ W ⊆ V := by
  dsimp only
  let π := OrbitSurface.projection Γ
  let W := π ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)
  let S := (Subtype.val : Space Γ C → OrbitSurface Γ) '' frontier U
  let S₀ := (Subtype.val : Space Γ C → OrbitSurface Γ) '' indexedCircle e i
  have hπCont := OrbitSurface.continuous_projection Γ
  have hπOpen := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  obtain ⟨hReg,hConn,_⟩ := actual_subsurface_ambient_full_lift Γ C hInv hClosed hConv U hU hIn x hπ
  have hFron : frontier W = π ⁻¹' S := by
    change frontier (π ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)) = π ⁻¹' S
    rw [← hπOpen.preimage_frontier_eq_frontier_preimage hπCont,
      frontier_image_of_closed_interior_carrier (imageDomain_closed Γ C hInv hClosed) U hIn]
  let g : C(LoopCircle,OrbitSurface Γ) := ⟨fun t => (e (i,t)).val.val,
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (e.continuous.comp (continuous_const.prodMk continuous_id)))⟩
  have hG : Injective g := by
    intro s t h
    change (e (i,s)).val.val = (e (i,t)).val.val at h
    exact congrArg Prod.snd (e.injective (Subtype.ext (Subtype.ext h)))
  have hGR : range g = S₀ := by
    ext a
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨(e (i,t)).val,⟨t,rfl⟩,rfl⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact mem_range_self t
  let G := ((g.continuous.isClosedEmbedding hG).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr hGR)
  have hGat (t : LoopCircle) : (G t).val = g t := rfl
  let h : ClosedLoop (OrbitSurface Γ) := ⟨g.comp ⟨Quot.mk loopCircleEndpoint,continuous_quot_mk⟩,
    congrArg g (Quot.sound ⟨rfl,rfl⟩)⟩
  have hSimple : h.Simple := by
    intro s hs t ht hst
    exact loopCircle_mk_injOn hs ht (hG hst)
  have hFH : ∀ t, π (F t) = h.map t := hF
  let f := wholeLift Γ F γ hEnd
  have hf := WP.V5.Stage1.FGCore.actual_essential_cuff_lift_is_embedded Γ h hSimple F hFH γ hγ hEnd
  have hfProj (t : ℝ) : π (f t) = (G (relativeFrontierRealParameter t)).val := by
    rw [hGat,relativeFrontierRealParameter_fraction]
    exact (periodicExtension_projection (deckHomeomorph Γ γ) F hEnd π
      (OrbitSurface.projection_smul Γ γ) t).trans (hF _)
  have hfFront : range f ⊆ frontier W := by
    rw [hFron]
    rintro _ ⟨t,rfl⟩
    change π (f t) ∈ S
    rw [hfProj]
    exact image_mono (by rintro _ ⟨s,rfl⟩; exact (e (i,s)).property)
      (G (relativeFrontierRealParameter t)).property
  have hLocalπ (y : ℍ) : ∃ V : Set ℍ, IsOpen V ∧ y ∈ V ∧ InjOn π V := by
    obtain ⟨r,hr,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ y
    refine ⟨Metric.ball y r,Metric.isOpen_ball,Metric.mem_ball_self hr,?_⟩
    intro a ha b hb hab
    have hab' : (fun q : Metric.ball y r => π q.val) ⟨a,ha⟩ =
        (fun q : Metric.ball y r => π q.val) ⟨b,hb⟩ := hab
    exact congrArg Subtype.val (hIso.injective hab')
  have hBaseIso : ∀ p ∈ S₀, ∃ O : Set (OrbitSurface Γ), IsOpen O ∧ p ∈ O ∧ O ∩ S ⊆ S₀ := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨V,hV,hpV,hVF⟩ := indexedCircle_locally_isolated e i p hp
    obtain ⟨O,hO,hEq⟩ := IsInducing.subtypeVal.isOpen_iff.mp hV
    refine ⟨O,hO,?_,?_⟩
    · change p ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) ⁻¹' O
      rwa [hEq]
    · rintro _ ⟨hy,⟨q,hq,rfl⟩⟩
      have hqO : q ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) ⁻¹' O := hy
      rw [hEq] at hqO
      exact ⟨q,hVF ⟨hqO,hq⟩,rfl⟩
  have hr : IsOpenMap relativeFrontierRealParameter :=
    loopCircleHomeomorphAddCircle.symm.isOpenMap.comp QuotientAddGroup.isOpenMap_coe
  have hfIso : ∀ p ∈ range f, ∃ V : Set ℍ, IsOpen V ∧ p ∈ V ∧ V ∩ frontier W ⊆ range f := by
    rw [hFron]
    exact lifted_open_parametrization_range_locally_isolated hπCont hLocalπ S S₀ G _ hr f hfProj hBaseIso
  obtain ⟨z,hz,hAttach,hVOpen,_,hPres,hNear⟩ := exists_actual_relative_line_exterior planeCoordinates.symm
    hReg (IsPathConnected.isConnected hConn).isPreconnected f hf hfFront hfIso
  let V := connectedComponentIn Wᶜ z
  have hBoundary : frontier V = range f := by
    rw [hVOpen.frontier_eq]
    exact hAttach
  refine ⟨z,hz,hAttach,hVOpen,le_antisymm
    (WP.V5.Stage1.FGCore.actual_cuff_exterior_stabilizer_le_zpowers Γ h hSimple F hFH γ hEnd V hBoundary) ?_,hNear⟩
  apply Subgroup.zpowers_le.mpr
  let A : ℍ ≃ₜ ℍ := Homeomorph.smul (γ : SL(2, ℝ))
  have hWInv : A '' W = W := by
    ext p
    constructor
    · rintro ⟨t,ht,rfl⟩
      change OrbitSurface.projection Γ (γ • t) ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) '' U
      rwa [OrbitSurface.projection_smul]
    · intro hp
      refine ⟨γ⁻¹ • p,?_,smul_inv_smul γ p⟩
      change OrbitSurface.projection Γ (γ⁻¹ • p) ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) '' U
      rwa [OrbitSurface.projection_smul]
  have hfInv : A '' range f = range f := by
    ext p
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t+1,wholeLift_add_one Γ F γ hEnd t⟩
    · rintro ⟨t,rfl⟩
      refine ⟨f (t-1),mem_range_self _,?_⟩
      change (γ : SL(2, ℝ)) • f (t-1) = f t
      rw [← wholeLift_add_one Γ F γ hEnd (t-1),sub_add_cancel]
  exact hPres A hWInv hfInv

end WP.V5.Stage1.SupportRelativeCandidate
