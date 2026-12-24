import Papers.WP.Proof.Local.GenuineCutModuli.ActualInteriorMarkedCut

/-! The given marking transports all numbered walls and their adjacent chambers. -/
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

variable {R : CofiniteSurfaceGroup} {n r : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
    {B : BorderedGeometry.{u, v}}
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
    (β : Fin r → B.curves.Primitive)

set_option maxHeartbeats 1200000 in
-- Include both the literal chambers and the quotient by the full represented deck group.
theorem interior_cut_labelled_chambers
    (hi : ∀ i, B.curves.trace (β i) ⊆ intrinsicInterior B)
    (hs : ∀ i, SimpleTrace B (β i))
    (hd : Pairwise (fun i j => Disjoint (B.curves.trace (β i)) (B.curves.trace (β j)))) :
    let Γ := R.val
    let Λ := BorderedWP.markedImage ρ
    let f := markedReferenceDeckEquiv ρ
    let b (i) := C.markedAxisEquiv.symm (B.curves.representative (β i))
    ∃ a : Fin r → PSLAxis Γ, IsSimpleCut Γ a ∧
      (∀ i, (a i).deck = primitiveReferenceWord ρ C (β i)) ∧
      ∃ (E : Vertex Γ a ≃ Vertex Λ b) (D : DownstairsVertex Γ a ≃ DownstairsVertex Λ b),
        (∀ d c, E (componentAction Γ a d c) = componentAction Λ b (f d) (E c)) ∧
        (∀ c, D (downstairsComponent Γ a c) = downstairsComponent Λ b (E c)) ∧
        (∀ c, Nonempty (componentStabilizer Γ a c ≃* componentStabilizer Λ b (E c))) ∧
        ∀ (i : Fin r) (d : Deck Γ) (c : Vertex Γ a),
          (orderedLiftedWall Γ a i d).val ⊆ frontier (componentRegion Γ a c) ↔
          (orderedLiftedWall Λ b i (f d)).val ⊆ frontier (componentRegion Λ b (E c)) := by
  intro Γ Λ f b
  obtain ⟨a,ha,hword⟩ := physical_tuple_reference_cut ρ C β hi hs hd
  have hb : IsSimpleCut Λ b := interior_marked_cut ρ C β hs hd
  have he (i) : (b i).deck = f (a i).deck := by
    rw [hword]
    exact (f.apply_symm_apply (b i).deck).symm
  obtain ⟨F,hF,hact⟩ := ρ.property.marking
  obtain ⟨E,hE,hwall⟩ := exists_original_relative_fine_chamber_transport Γ Λ a b ha hb f he
    R.property.2 F hF hact
  refine ⟨a,ha,hword,E,originalTransportedDownstairsEquiv Γ Λ a b ha hb f E hE,hE,
    originalTransportedDownstairsEquiv_apply Γ Λ a b ha hb f E hE,
    fun c => ⟨originalTransportedComponentStabilizerEquiv Γ Λ a b f E hE c⟩,?_⟩
  intro i d c
  have h := hwall c (orderedLiftedWall Γ a i d)
  rwa [originalTransportedWallEquiv_ordered] at h

end WP.V5.Local.BorderedSource
