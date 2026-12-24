import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.PhysicalAnnulusSlice
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.PhysicalExteriorPolarSupport
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualCyclicExteriorCusp
import Papers.WP.Proof.Geometry.ActualRelativeExterior.Closure

/-! The original physical cyclic exterior is exactly the annulus slice
between its true physical axis and its original attaching circle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
open WP.Topology.ActualEssentialAnnulus WP.Topology.PeriodicPathLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.RelativeIncidence

/-- Transport of the full original physical annulus model, preserving
both particular attaching circles and the physical endpoint. -/
theorem relativeBoundaryAnnulus_image_homeomorph {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (V A B : Set X)
    (h : RelativeBoundaryAnnulus V A B) : RelativeBoundaryAnnulus (e '' V) (e '' A) (e '' B) := by
  obtain ⟨F,hF,hA,hB⟩ := h
  let G := F.trans ((e.image (closure V)).trans (Homeomorph.setCongr (e.image_closure V)))
  have hG (a : LoopCircle × unitInterval) : (G a).val = e (F a).val := rfl
  refine ⟨G,?_,?_,?_⟩
  · change (fun a => (G a).val) '' _ = _
    rw [show (fun a => (G a).val) = e ∘ (fun a => (F a).val) from funext hG,image_comp,hF]
  · change range (fun z => (G (z,0)).val) = _
    rw [show (fun z => (G (z,0)).val) = e ∘ (fun z => (F (z,0)).val) from
      funext (fun z => hG (z,0)),range_comp,hA]
  · change range (fun z => (G (z,1)).val) = _
    rw [show (fun z => (G (z,1)).val) = e ∘ (fun z => (F (z,1)).val) from
      funext (fun z => hG (z,1)),range_comp,hB]

/-- The incomplete exterior cut by the original physical boundary
retains its whole actual compact annulus and both original attaching
sets in the actual cyclic subgroup quotient. -/
theorem actual_cyclic_physical_exterior_is_relativeBoundaryAnnulus
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C) (hConv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (F : C(unitInterval, ℍ))
    (γ : Γ) (hγ : γ ≠ 1) (hHyp : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (V : Set ℍ) (hVOpen : IsOpen V) (hVConn : IsConnected V)
    (hVInv : Invariant (Subgroup.zpowers (γ : SL(2, ℝ))) V)
    (hAttach : closure V \ V = range (wholeLift Γ F γ hEnd))
    (hLIn : range (wholeLift Γ F γ hEnd) ⊆ interior C)
    (hAxis : frontier C ∩ V = range (hyperbolicAxis γ hHyp)) :
    let q := OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ)))
    RelativeBoundaryAnnulus (q '' (V ∩ C)) (q '' range (wholeLift Γ F γ hEnd))
      (q '' range (hyperbolicAxis γ hHyp)) := by
  dsimp only
  let H := Subgroup.zpowers (γ : SL(2, ℝ))
  let hH : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hH
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hH
  let q := OrbitSurface.projection H
  let L := range (wholeLift Γ F γ hEnd)
  let P := range (hyperbolicAxis γ hHyp)
  let g := cyclicLoop Γ γ F hEnd
  have hg : g.Simple := SubgroupLoops.projectedLoop_simple H Γ hH f hf F hF
    (cyclicGenerator Γ γ) hEnd
  have hEss : basedClass g ≠ 1 := cyclicLoop_basedClass_ne_one Γ γ hγ F hEnd
  have hTrace : q '' L = g.trace := by
    change q '' range (wholeLift Γ F γ hEnd) = _
    rw [←range_comp]
    change range (q ∘ periodicExtension (deckHomeomorph Γ γ) F hEnd) = range (q ∘ F)
    exact periodicExtension_projected_range (deckHomeomorph Γ γ) F hEnd q
      (OrbitSurface.projection_smul H ⟨γ,Subgroup.mem_zpowers _⟩)
  have hCy := actual_cyclic_projected_whole_exterior_is_relativeCusp Γ f hf F γ hγ hEnd hF V
    hVOpen hVConn hVInv hAttach
  have hCyAttach : closure (q '' V) \ (q '' V) = q '' L := relativeCusp_attachment hCy
  have hPFront : P ⊆ frontier C := by
    change range (hyperbolicAxis γ hHyp) ⊆ frontier C
    rw [←hAxis]
    exact inter_subset_left
  obtain ⟨E,hPhys,hSide,hStrict⟩ := actual_physical_axis_polar_support γ hHyp C hConv o ho hPFront
  let V' := E '' (q '' V)
  let C' := E '' (q '' C)
  let g' := mapLoop (homeomorphMap E) g
  have hTrace' : g'.trace = E '' (q '' L) := (mapLoop_trace _ _).trans (congrArg (fun S => E '' S) hTrace.symm)
  have hq := OrbitSurface.isOpenQuotientMap_projection H
  have hCInv : Invariant H C := fun k z hz => hInv ⟨k.val,hH k.property⟩ z hz
  have hC' : IsClosed C' := E.isClosedMap _ (imageDomain_closed H C hCInv hClosed)
  have hV' : IsOpen V' := E.isOpenMap _ (hq.isOpenMap _ hVOpen)
  have hConn' : IsConnected V' := (hVConn.image _ hq.continuous.continuousOn).image _ E.continuous.continuousOn
  have hAttach' : closure V' \ V' = g'.trace := by
    rw [←E.image_closure,←image_sdiff E.injective,hCyAttach,hTrace']
  have hFrontC : frontier (q '' C) = q '' frontier C := by
    rw [←preimage_frontier H C hCInv]
    exact (image_preimage_eq _ hq.surjective).symm
  have hIntersect (T : Set ℍ) : (q '' T) ∩ (q '' V) = q '' (T ∩ V) := by
    have hSat : q ⁻¹' q '' V = V := preimage_imageDomain H V hVInv
    apply le_antisymm _ (image_inter_subset _ _ _)
    rintro y ⟨⟨z,hz,rfl⟩,hy⟩
    have hz' : z ∈ q ⁻¹' q '' V := hy
    exact ⟨z,⟨hz,hSat ▸ hz'⟩,rfl⟩
  have hPhys' : frontier C' ∩ V' = {a | ‖a.val‖ = 1} := by
    change frontier (E '' (q '' C)) ∩ E '' (q '' V) = _
    rw [←E.image_frontier,←image_inter E.injective,hFrontC,hIntersect,hAxis,hPhys]
  have hGInt : g'.trace ⊆ interior C' := by
    rw [hTrace',←E.image_interior]
    apply image_mono
    exact (image_mono hLIn).trans
      (interior_maximal (image_mono interior_subset) (hq.isOpenMap _ isOpen_interior))
  have hOuter : ∀ a ∈ g'.trace, 1 < ‖a.val‖ := by
    rw [hTrace']
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact hStrict a (hLIn ha)
  have hSide' : ∀ a ∈ C', 1 ≤ ‖a.val‖ := by
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact hSide a ha
  have h := relativeBoundaryAnnulus_punctured_physical_slice g'
    (mapLoop_homeomorph_simple E g hg) (mapLoop_homeomorph_essential E g hEss)
    hOuter V' C' hV' hConn' hAttach' hC' hSide' hGInt hPhys'
  have hBack := relativeBoundaryAnnulus_image_homeomorph E.symm _ _ _ h
  have hV'C' : E.symm '' (V' ∩ C') = q '' (V ∩ C) := by
    change E.symm '' (E '' (q '' V) ∩ E '' (q '' C)) = _
    rw [inter_comm,←image_inter E.injective,hIntersect,inter_comm C V]
    exact E.symm_image_image _
  have hLeft : E.symm '' g'.trace = q '' L := hTrace' ▸
    (show E.symm '' (E '' (q '' L)) = q '' L from E.symm_image_image _)
  have hRight : E.symm '' {a : PuncturedPlane | ‖a.val‖ = 1} = q '' P := hPhys ▸
    (show E.symm '' (E '' (q '' P)) = q '' P from E.symm_image_image _)
  rwa [hV'C',hLeft,hRight] at hBack

end WP.V5.Stage1.SupportRelativeCandidate
