import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualAmbientFullLift

/-! Comparison of the literal original convex-quotient complement with
its connected clipping of the ambient-orbit exterior component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

/-- The closure of the clipped exterior is the clipped ambient closure
when all new boundary points of the full exterior lie in the interior
of the closed clipping domain. -/
theorem closure_inter_of_attachment_subset_interior {X : Type} [TopologicalSpace X]
    (V C : Set X) (hC : IsClosed C) (hAttach : closure V \ V ⊆ interior C) :
    closure (V ∩ C) = closure V ∩ C := by
  apply le_antisymm (subset_inter (closure_mono inter_subset_left)
    (closure_minimal inter_subset_right hC))
  intro x hx
  by_cases hV : x ∈ V
  · exact subset_closure ⟨hV,hx.2⟩
  · have hxI := hAttach ⟨hx.1,hV⟩
    apply mem_closure_iff.mpr
    intro S hS hxS
    obtain ⟨y,hyS,hyV⟩ := mem_closure_iff.mp hx.1 (S ∩ interior C) (hS.inter isOpen_interior) ⟨hxS,hxI⟩
    exact ⟨y,hyS.1,hyV,interior_subset hyS.2⟩

/-- A connected clipping of an ambient orbit component is the complete
original relative component through the selected original point. -/
theorem actual_projected_clipped_component_eq
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (U : Set (Space Γ C)) (p : Space Γ C) (hp : p ∈ Uᶜ)
    (hConn : IsPreconnected (connectedComponentIn
      (((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)ᶜ) p.val ∩ imageDomain Γ C)) :
    (Subtype.val : Space Γ C → OrbitSurface Γ) '' connectedComponentIn Uᶜ p =
      connectedComponentIn (((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)ᶜ) p.val ∩ imageDomain Γ C := by
  let K := (Subtype.val : Space Γ C → OrbitSurface Γ) '' U
  let D := connectedComponentIn Kᶜ p.val
  let A : Set (Space Γ C) := Subtype.val ⁻¹' D
  have hP : ∀ a : Space Γ C, a.val ∈ K ↔ a ∈ U := by
    intro a
    change a.val ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) '' U ↔ a ∈ U
    constructor
    · rintro ⟨b,hb,he⟩
      exact (Subtype.ext he : b = a) ▸ hb
    · intro h
      exact mem_image_of_mem Subtype.val h
  have hImg : (Subtype.val : Space Γ C → OrbitSurface Γ) '' A = D ∩ imageDomain Γ C := by
    rw [Subtype.image_preimage_val,inter_comm]
  have hA : A ⊆ Uᶜ := fun a ha h => (connectedComponentIn_subset Kᶜ p.val ha) ((hP a).mpr h)
  have hpA : p ∈ A := mem_connectedComponentIn (fun h => hp ((hP p).mp h))
  have hAPre : IsPreconnected A := IsInducing.subtypeVal.isPreconnected_image.mp (hImg.symm ▸ hConn)
  have hDA : connectedComponentIn Uᶜ p = A := by
    refine le_antisymm ?_ (hAPre.subset_connectedComponentIn hpA hA)
    have hDA' : (Subtype.val : Space Γ C → OrbitSurface Γ) '' connectedComponentIn Uᶜ p ⊆ D := by
      have hSub : (Subtype.val : Space Γ C → OrbitSurface Γ) '' connectedComponentIn Uᶜ p ⊆ Kᶜ := by
        rintro _ ⟨a,ha,rfl⟩ h
        exact (connectedComponentIn_subset Uᶜ p ha) ((hP a).mp h)
      have hPre : IsPreconnected ((Subtype.val : Space Γ C → OrbitSurface Γ) ''
          connectedComponentIn Uᶜ p) :=
        isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
      exact hPre.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hp)) hSub
    exact fun _ h => hDA' (mem_image_of_mem _ h)
  rw [hDA]
  exact hImg

end WP.V5.Stage1.SupportRelativeCandidate
