import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualClippedPeriodicDescent
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.CompactExteriorProjection
import Papers.WP.Proof.Geometry.ActualRelativeExterior.Closure

/-! Exact actual orbit models are transported through the established
closure homeomorphisms. The original attaching images are retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.V5.Stage1.RelativeIncidence

/-- The same compact complementary disk projects homeomorphically with
the same entire attaching curve in the original quotient. -/
theorem actual_compact_exterior_disk_projects
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (W : Set ℍ) (hInv : Invariant Γ W) (z : ℍ) (hz : z ∈ Wᶜ)
    (V : Set ℍ) (hV : V = connectedComponentIn Wᶜ z) (L : Set ℍ)
    (hDisk : RelativeDisk V L) (hK : IsCompact (closure V)) (hLW : L ⊆ W)
    (hInj : InjOn (OrbitSurface.projection Γ) L) :
    RelativeDisk (OrbitSurface.projection Γ '' V) (OrbitSurface.projection Γ '' L) := by
  let π := OrbitSurface.projection Γ
  have hAtt : closure V \ V = L := relativeDisk_attachment hDisk
  have hP := projection_injOn_compact_exterior_closure Γ W hInv z hz V hV hK
    (hAtt.symm ▸ hLW) (hAtt.symm ▸ hInj)
  have hπ := OrbitSurface.continuous_projection Γ
  have hCl : π '' closure V = closure (π '' V) :=
    (image_closure_subset_closure_image hπ).antisymm
      (closure_minimal (image_mono subset_closure) (hK.image hπ).isClosed)
  let Q (a : closure V) : closure (π '' V) := ⟨π a.val,hCl ▸ mem_image_of_mem π a.property⟩
  have hQ : Bijective Q := by
    refine ⟨fun a b he => Subtype.ext (hP a.property b.property (congrArg Subtype.val he)),?_⟩
    intro b
    have hb : b.val ∈ π '' closure V := hCl.symm ▸ b.property
    obtain ⟨a,ha,he⟩ := hb
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩
  let : CompactSpace (closure V) := isCompact_iff_compactSpace.mp hK
  let E := (hπ.comp continuous_subtype_val).subtype_mk (fun a => (Q a).property)
      |>.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Q hQ)
  obtain ⟨F,hF,hA⟩ := hDisk
  let B := F.trans E
  have hEval (a : ClosedDisk) : (B a).val = π (F a).val := rfl
  refine ⟨B,?_,?_⟩
  · change (fun a => (B a).val) '' _ = _
    rw [show (fun a => (B a).val) = π ∘ (fun a => (F a).val) from funext hEval,image_comp,hF]
  · change (fun a => (B a).val) '' _ = _
    rw [show (fun a => (B a).val) = π ∘ (fun a => (F a).val) from funext hEval,image_comp,hA]

/-- A physical annulus in the genuine cyclic cover descends as the
same relative annulus in the original orbit surface. -/
theorem actual_clipped_relativeBoundaryAnnulus_projects
    (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (V A B : Set ℍ)
    (hModel : RelativeBoundaryAnnulus (OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) '' V)
      (OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) '' A)
      (OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) '' B))
    (E : closure (OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) '' V) ≃ₜ
      closure (OrbitSurface.projection Γ '' V))
    (hE : ∀ a, (E a).val = SubgroupLoops.inclusion (Subgroup.zpowers (γ : SL(2, ℝ))) Γ
      (Subgroup.zpowers_le.mpr γ.property) a.val) :
    RelativeBoundaryAnnulus (OrbitSurface.projection Γ '' V) (OrbitSurface.projection Γ '' A)
      (OrbitSurface.projection Γ '' B) := by
  let H := Subgroup.zpowers (γ : SL(2, ℝ))
  let p := SubgroupLoops.inclusion H Γ (Subgroup.zpowers_le.mpr γ.property)
  let q := OrbitSurface.projection H
  let π := OrbitSurface.projection Γ
  obtain ⟨F,hF,hA,hB⟩ := hModel
  let G := F.trans E
  have hG (a : LoopCircle × unitInterval) : (G a).val = p (F a).val := hE _
  have hMaps (S : Set ℍ) : p '' (q '' S) = π '' S := by rw [image_image]; rfl
  refine ⟨G,?_,?_,?_⟩
  · change (fun a => (G a).val) '' _ = _
    rw [show (fun a => (G a).val) = p ∘ (fun a => (F a).val) from funext hG,image_comp,hF,hMaps]
  · change range (fun z => (G (z,0)).val) = _
    rw [show (fun z => (G (z,0)).val) = p ∘ (fun z => (F (z,0)).val) from
      funext (fun z => hG (z,0)),range_comp,hA,hMaps]
  · change range (fun z => (G (z,1)).val) = _
    rw [show (fun z => (G (z,1)).val) = p ∘ (fun z => (F (z,1)).val) from
      funext (fun z => hG (z,1)),range_comp,hB,hMaps]

end WP.V5.Stage1.SupportRelativeCandidate
