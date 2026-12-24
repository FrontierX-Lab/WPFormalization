import Papers.WP.Proof.Local.GenuineCutModuli.ActualPlacedInteriorCutTraces
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualNestedFiniteComponent
import Papers.WP.Proof.Geometry.ActualCoreInterior.Convex
import Papers.WP.Proof.Local.CutTree.ComponentConvexity
import Papers.WP.Proof.Local.CoreMarking.CoreInvariance

/-! Every physical interior-cut chamber meets the true core in one connected region. -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false


open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource

universe u v w
open WP.V5.Local.CoreCover WP.V5.GenuineChildCut
open WP.V5.Local.Statements

open WP.Critical.PantsCluster
open private marked_axis_in_core from Papers.WP.Proof.Local.BorderedSource.PrimitiveCoordinates

variable {B : BorderedGeometry.{u, v}} {Γ : SurfaceGroup}

open WP.V5.BoundaryRelabelProposal
open private fine_chamber_meets_invariant_open from
  Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualNestedFiniteComponent
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.ConvexDomain Metric

theorem actual_axis_in_core_interior (C : CoreCoordinateRealization B.surface Γ)
    (γ : B.curves.Primitive) (hi : B.curves.trace γ ⊆ intrinsicInterior B) :
    range (C.markedAxisEquiv.symm (B.curves.representative γ)).axis ⊆
      interior (coreDomain Γ.val.group) := by
  let b := C.markedAxisEquiv.symm (B.curves.representative γ)
  rintro _ ⟨t,rfl⟩
  have h := (C.marked_axis_class_length_trace B.curves b).2
  rw [show C.markedAxisEquiv b = B.curves.representative γ from
    C.markedAxisEquiv.apply_symm_apply _,B.curves.class_representative] at h
  apply (coordinate_interior_iff C (marked_axis_in_core b t)).mp
  apply hi
  rw [h]
  exact ⟨_,mem_range_self t,rfl⟩

theorem actual_chamber_core_connected {R : CofiniteSurfaceGroup} {n r : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
    (β : Fin r → B.curves.Primitive)
    (hi : ∀ i, B.curves.trace (β i) ⊆ intrinsicInterior B)
    (hs : ∀ i, SimpleTrace B (β i))
    (hd : Pairwise (fun i j => Disjoint (B.curves.trace (β i)) (B.curves.trace (β j)))) :
    let Λ := BorderedWP.markedImage ρ
    let b (i) := C.markedAxisEquiv.symm (B.curves.representative (β i))
    ∀ c : Vertex Λ b, IsConnected (interior (coreDomain Λ.val.group) ∩ componentRegion Λ b c) := by
  intro Λ b c
  let U := coreDomain Λ.val.group
  have hinv (d : Deck Λ) : (fun x : ℍ => (d : PSL2) • x) '' interior U = interior U := by
    let F := (IsometryEquiv.constSMul (d : PSL2) : ℍ ≃ᵢ ℍ).toHomeomorph
    exact (F.image_interior U).trans (congrArg interior (coreDomain_smul Λ d))
  refine ⟨fine_chamber_meets_invariant_open Λ b (interior_marked_cut ρ C β hs hd)
    (interior U) isOpen_interior hinv ρ.property.core_interior_nonempty
    (fun i => actual_axis_in_core_interior C _ (hi i)) c,?_⟩
  have he : IsEmbedding klein := by
    change IsEmbedding ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact IsEmbedding.subtypeVal.comp kleinHomeomorph.isEmbedding
  have ho : IsOpenMap klein := by
    change IsOpenMap ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  have hK : klein '' interior U = interior (klein '' U) := by
    apply Subset.antisymm (ho.image_interior_subset U)
    rintro w hw
    obtain ⟨z,hz,rfl⟩ := interior_subset hw
    refine ⟨z,?_,rfl⟩
    have hp : z ∈ klein ⁻¹' interior (klein '' U) := hw
    rwa [ho.preimage_interior_eq_interior_preimage he.continuous,
      Set.preimage_image_eq _ he.injective] at hp
  apply he.isInducing.isPreconnected_image.mp
  change IsPreconnected (klein '' (interior U ∩ componentRegion Λ b c))
  rw [Set.image_inter he.injective,hK]
  exact ((convex_klein_image U (coreDomain_convex _)).interior.inter
    (componentRegion_klein_convex Λ b c)).isPreconnected

end WP.V5.Local.BorderedSource
