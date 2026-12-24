import Papers.WP.Proof.Local.GenuineCutModuli.ActualGluedChamberPartition

/-! Actual connected components after deletion, indexed by marked downstairs vertices. -/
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
open WP.V5.Stage1.IntrinsicCompletion
variable {B : BorderedGeometry.{u, v}} {R : CofiniteSurfaceGroup} {n r : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
    (Q : IntrinsicPiece B)
    (C : CoreCoordinateRealization Q.model.surface (BorderedWP.markedImage ρ))
    (β : Fin r → Q.model.curves.Primitive)
    (hi : ∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model)
    (hs : ∀ i, SimpleTrace Q.model (β i))
    (hd : Pairwise (fun i j => Disjoint (Q.model.curves.trace (β i)) (Q.model.curves.trace (β j))))
    (q : PSL2)

local notation "Γ" => BorderedWP.markedImage ρ
local notation "U" => interior (coreDomain (Deck Γ))
local notation "b" => fun i => C.markedAxisEquiv.symm (Q.model.curves.representative (β i))
local notation "p" => fun x : ℍ => B.surface.project (q • x)
local notation "D" => gluedChamberImage ρ Q C β q

variable
    (hp : ∀ (x : ℍ) (hx : x ∈ coreDomain (BorderedWP.markedImage ρ).val.group),
      Q.point (C.point ⟨projection (BorderedWP.markedImage ρ) x, ⟨x, hx, rfl⟩⟩) =
        B.surface.project (q • x))

local notation "S" => cutPieceImage Q β

include hi hs hd hp in
theorem glued_chamber_component (hc : B.surface.domain = univ)
    (c : Vertex Γ (b)) {x : B.surface.Point} (hx : x ∈ D c) :
    connectedComponentIn S x = D c := by
  classical
  have hpart := glued_chamber_cover ρ Q C β hi q hp
  have hsD : D c ⊆ S := by rw [hpart]; exact subset_iUnion _ c
  have hD := glued_chamber_open_connected ρ Q C β hi hs hd q hc
  let V := ⋃ d : {d : Vertex Γ (b) // D c ≠ D d}, D d.val
  have ho : IsOpen V := isOpen_iUnion fun d => (hD d.val).1
  have hj : Disjoint (D c) V := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨d,hd'⟩ := mem_iUnion.mp hz'
    exact d.property (glued_chamber_same_image ρ Q C β hs hd q hp c d.val
      (glued_chamber_overlap_readout ρ Q C β hs hd q hp c d.val ⟨z,hz,hd'⟩))
  have hV : S ⊆ D c ∪ V := by
    rw [hpart]
    intro z hz
    obtain ⟨d,hz⟩ := mem_iUnion.mp hz
    by_cases he : D c = D d
    · exact Or.inl (he.symm ▸ hz)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨d,he⟩,hz⟩)
  exact Subset.antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (hD c).1 ho hj ((connectedComponentIn_subset _ _).trans hV)
    ⟨x,mem_connectedComponentIn (hsD hx),hx⟩)
    ((hD c).2.isPreconnected.subset_connectedComponentIn hx hsD)

include hi hs hd hp in
theorem glued_chamber_component_equiv (hc : B.surface.domain = univ) :
    ∃ e : DownstairsVertex Γ (b) ≃ ConnectedComponents (S),
      ∀ (c : Vertex Γ (b)) (x : S), x.val ∈ D c ↔
        ConnectedComponents.mk x = e (downstairsComponent Γ (b) c) := by
  classical
  have hpart := glued_chamber_cover ρ Q C β hi q hp
  have hD := glued_chamber_open_connected ρ Q C β hi hs hd q hc
  have h (v : DownstairsVertex Γ (b)) :
      ∃ y : S, ∀ c : Vertex Γ (b), downstairsComponent Γ (b) c = v → y.val ∈ D c := by
    obtain ⟨a,rfl⟩ := downstairsComponent_surjective Γ (b) v
    obtain ⟨x,hx⟩ := (hD a).2.nonempty
    refine ⟨⟨x,hpart.symm ▸ mem_iUnion.mpr ⟨a,hx⟩⟩,?_⟩
    intro c he
    rw [glued_chamber_same_image ρ Q C β hs hd q hp c a he]
    exact hx
  choose y hy using h
  let f (v : DownstairsVertex Γ (b)) := ConnectedComponents.mk (y v)
  have he (c : Vertex Γ (b)) (x : S) : x.val ∈ D c ↔
      ConnectedComponents.mk x = f (downstairsComponent Γ (b) c) := by
    let v := downstairsComponent Γ (b) c
    rw [← glued_chamber_component ρ Q C β hi hs hd q hp hc c (hy v c rfl),
      connectedComponentIn_eq_image (y v).property]
    exact (Subtype.val_injective.mem_set_image).trans ConnectedComponents.coe_eq_coe'.symm
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,he⟩
  · intro u v huv
    obtain ⟨a,rfl⟩ := downstairsComponent_surjective Γ (b) u
    obtain ⟨c,rfl⟩ := downstairsComponent_surjective Γ (b) v
    exact glued_chamber_overlap_readout ρ Q C β hs hd q hp a c
      ⟨_,hy _ a rfl,(he c _).mpr huv⟩
  · intro z
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe z
    have hx : x.val ∈ ⋃ c : Vertex Γ (b), D c := (congrArg (x.val ∈ ·) hpart).mp x.property
    obtain ⟨c,hx⟩ := mem_iUnion.mp hx
    exact ⟨_,((he c x).mp hx).symm⟩

end WP.V5.Local.BorderedSource
