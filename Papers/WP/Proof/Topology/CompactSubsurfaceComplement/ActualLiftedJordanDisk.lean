import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.PlanarJordanExterior
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.LiftedFrontierCircle
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualAmbientFullLift
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.AmbientDiskContainment
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates

/-! The compact Jordan branch of the original lifted frontier has a full
actual disk exterior, wholly contained in the convex covering domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.SubsurfaceCandidate
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Topology.SimpleLoopPrimitive

/-- A literal closed lift of one original frontier-circle index bounds an
actual disk component of the complement of the full lift. The full closed
actual disk lies in the same original convex covering domain. -/
theorem actual_lifted_frontier_circle_cuts_off_disk_with_local_side
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hNC : ¬ IsCyclic Γ)
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C) (hConv : GeodesicallyConvex C)
    (U : Set (Space Γ C)) [PathConnectedSpace U] (hU : closure (interior U) = U)
    (hIn : U ⊆ surfaceInterior Γ C) (x : U)
    (hπ : Surjective (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(U,Space Γ C)) x))
    {k : ℕ} (e : (Fin k × LoopCircle) ≃ₜ frontier U) (i : Fin k)
    (f : C(LoopCircle,ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (f t) = (e (i,t)).val.val) :
    let W := OrbitSurface.projection Γ ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)
    ∃ z ∈ Wᶜ, let V := connectedComponentIn Wᶜ z
      RelativeDisk V (range f) ∧ IsCompact (closure V) ∧ frontier (closure V) = range f ∧
      closure V ⊆ C ∧
        ∀ p ∈ range f, ∃ O : Set ℍ, IsOpen O ∧ p ∈ O ∧ O \ W ⊆ V := by
  dsimp only
  let π := OrbitSurface.projection Γ
  let W := π ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)
  let S := (Subtype.val : Space Γ C → OrbitSurface Γ) '' frontier U
  have hπCont := OrbitSurface.continuous_projection Γ
  have hπOpen := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  obtain ⟨hReg,hConn,hWi⟩ := actual_subsurface_ambient_full_lift Γ C hInv hClosed hConv U hU hIn x hπ
  have hKC : IsClosed (imageDomain Γ C) := by
    apply ((isQuotientMap_iff_isClosed.mp
      (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap).2 _).mpr
    rw [preimage_imageDomain Γ C hInv]
    exact hClosed
  have hFron : frontier W = π ⁻¹' S := by
    change frontier (π ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)) = π ⁻¹' S
    rw [← hπOpen.preimage_frontier_eq_frontier_preimage hπCont,
      frontier_image_of_closed_interior_carrier hKC U hIn]
  let g : C(LoopCircle,OrbitSurface Γ) := ⟨fun t => (e (i,t)).val.val,
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (e.continuous.comp (continuous_const.prodMk continuous_id)))⟩
  have hG : Injective g := by
    intro s t h
    change (e (i,s)).val.val = (e (i,t)).val.val at h
    have he := e.injective (Subtype.ext (Subtype.ext h))
    exact congrArg (fun p : Fin k × LoopCircle => p.2) he
  have hgF : ∀ t, π (f t) = g t := hF
  have hFI : Injective f := by
    intro s t h
    exact hG ((hgF s).symm.trans ((congrArg π h).trans (hgF t)))
  have hFB : range f ⊆ frontier W := by
    rw [hFron]
    rintro _ ⟨t,rfl⟩
    change π (f t) ∈ S
    rw [hgF]
    exact ⟨(e (i,t)).val,(e (i,t)).property,rfl⟩
  have hLocalπ (y : ℍ) : ∃ V : Set ℍ, IsOpen V ∧ y ∈ V ∧ InjOn π V := by
    obtain ⟨r,hr,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ y
    refine ⟨Metric.ball y r,Metric.isOpen_ball,Metric.mem_ball_self hr,?_⟩
    intro a ha b hb h
    have he : (fun t : Metric.ball y r => π t.val) ⟨a,ha⟩ =
        (fun t : Metric.ball y r => π t.val) ⟨b,hb⟩ := h
    exact congrArg Subtype.val (hIso.injective he)
  have hBaseIso : ∀ p ∈ range g, ∃ O : Set (OrbitSurface Γ),
      IsOpen O ∧ p ∈ O ∧ O ∩ S ⊆ range g := by
    rintro _ ⟨d,rfl⟩
    have hp : (e (i,d)).val ∈ indexedCircle e i := ⟨d,rfl⟩
    obtain ⟨V,hV,hpV,hVF⟩ := indexedCircle_locally_isolated e i _ hp
    obtain ⟨O,hO,hEq⟩ := IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hV
    refine ⟨O,hO,?_,?_⟩
    · change (e (i,d)).val ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) ⁻¹' O
      rwa [hEq]
    · rintro _ ⟨hx,⟨p,hp,rfl⟩⟩
      have hpO : p ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) ⁻¹' O := hx
      rw [hEq] at hpO
      obtain ⟨b,hb⟩ := hVF ⟨hpO,hp⟩
      exact ⟨b,congrArg Subtype.val hb⟩
  have hfIso : ∀ p ∈ range f, ∃ V : Set ℍ,
      IsOpen V ∧ p ∈ V ∧ V ∩ frontier W ⊆ range f := by
    rw [hFron]
    exact lifted_compact_range_locally_isolated hπCont hLocalπ f g hG hgF S hBaseIso
  have hWInv : Invariant Γ W := by
    intro γ z hz
    change OrbitSurface.projection Γ (γ • z) ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) '' U
    rw [OrbitSurface.projection_smul]
    exact hz
  have hNon : ¬ IsCompact W := actual_invariant_nonempty_not_isCompact Γ hNC W hWInv hConn.nonempty
  let f₁ : C(Metric.sphere (0 : ℂ) 1,ℍ) := f.comp ⟨circleDomain.symm,circleDomain.symm.continuous⟩
  have hRange : range f₁ = range f := circleDomain.symm.surjective.range_comp f
  let chart := Complex.equivRealProdCLM.toHomeomorph.trans planeCoordinates.symm
  obtain ⟨P,hP,hPW,hDisk,hPComp,hNear⟩ := exists_actual_relative_jordan_disk_with_local_side chart hReg (IsPathConnected.isConnected hConn).isPreconnected hNon
    f₁ (hFI.comp circleDomain.symm.injective) (hRange.symm ▸ hFB) (hRange.symm ▸ hfIso)
  obtain ⟨z,hz⟩ := hP
  obtain ⟨hDisk',hComp,hFront⟩ := hDisk z hz
  rw [hRange] at hDisk' hFront
  refine ⟨z,hPW hz,hDisk',hComp,hFront,?_,?_⟩
  · apply compact_subdomain_of_frontier_subset_convex _ C hComp hConv
    rw [hFront]
    exact hFB.trans ((hReg ▸ isClosed_closure).frontier_subset.trans (hWi.trans interior_subset))
  · intro p hp
    obtain ⟨O,hO,hpO,hOP⟩ := hNear p (hRange.symm ▸ hp)
    exact ⟨O,hO,hpO,hOP.trans (le_of_eq (hPComp z hz).symm)⟩

/-- The compact Jordan branch retains the previously verified original
closed disk, with the same type and projected attaching circle. -/
theorem actual_lifted_frontier_circle_cuts_off_disk
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hNC : ¬ IsCyclic Γ)
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C) (hConv : GeodesicallyConvex C)
    (U : Set (Space Γ C)) [PathConnectedSpace U] (hU : closure (interior U) = U)
    (hIn : U ⊆ surfaceInterior Γ C) (x : U)
    (hπ : Surjective (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(U,Space Γ C)) x))
    {k : ℕ} (e : (Fin k × LoopCircle) ≃ₜ frontier U) (i : Fin k)
    (f : C(LoopCircle,ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (f t) = (e (i,t)).val.val) :
    let W := OrbitSurface.projection Γ ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)
    ∃ z ∈ Wᶜ, let V := connectedComponentIn Wᶜ z
      RelativeDisk V (range f) ∧ IsCompact (closure V) ∧ frontier (closure V) = range f ∧
      closure V ⊆ C := by
  obtain ⟨z,hz,hDisk,hK,hFront,hC,_⟩ :=
    actual_lifted_frontier_circle_cuts_off_disk_with_local_side Γ hNC C hInv hClosed hConv
      U hU hIn x hπ e i f hF
  exact ⟨z,hz,hDisk,hK,hFront,hC⟩

end WP.V5.Stage1.SupportRelativeCandidate
