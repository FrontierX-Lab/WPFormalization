import Papers.WP.Proof.Local.GenuineCutModuli.ActualGluedChamberImages

/-! The exact open pieces after deleting the numbered ambient traces. -/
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

include hs hd hp in
theorem glued_chamber_same_image (c d : Vertex Γ (b))
    (he : downstairsComponent Γ (b) c = downstairsComponent Γ (b) d) :
    D c = D d := by
  suffices h : ∀ v w : Vertex Γ (b),
      downstairsComponent Γ (b) v = downstairsComponent Γ (b) w → D v ⊆ D w from
    Subset.antisymm (h c d he) (h d c he.symm)
  intro v w hvw
  obtain ⟨g,rfl⟩ := (CutTree.Classical.downstairs_component_orbit Γ (b)
    (interior_marked_cut ρ C β hs hd) v w).mp hvw
  rintro _ ⟨x,⟨hx,hv⟩,rfl⟩
  let F := (IsometryEquiv.constSMul (g : PSL2) : ℍ ≃ᵢ ℍ).toHomeomorph
  have hF : F '' U = U :=
    (F.image_interior _).trans (congrArg interior (coreDomain_smul Γ g))
  have hx' : (g : PSL2) • x ∈ U := hF ▸ mem_image_of_mem F hx
  refine ⟨_,⟨hx',?_⟩,?_⟩
  · rw [componentRegion_move]
    exact ⟨x,hv,rfl⟩
  · exact (hp _ (interior_subset hx')).symm.trans
      ((congrArg (Q.point ∘ C.point) (Subtype.ext (projection_smul Γ g x))).trans
        (hp x (interior_subset hx)))

def cutPieceImage : Set B.surface.Point :=
  {z | z ∈ Q.point '' intrinsicInterior Q.model ∧
    ∀ i, z ∉ B.curves.trace (Q.primitiveProjection (β i))}

include hi hp in
theorem glued_chamber_cover :
    cutPieceImage Q β = ⋃ c : Vertex Γ (b), D c := by
  ext z
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hcut⟩
    obtain ⟨⟨_,x,hx,rfl⟩,rfl⟩ := C.point.surjective y
    have hxi := (coordinate_interior_iff C hx).mp hy
    rw [hp x hx] at hcut ⊢
    have h : x ∈ CutTree.cutOpen Γ (b) := by
      intro he
      obtain ⟨i,h⟩ := mem_iUnion.mp he
      exact hcut i ((placed_interior_trace_iff Q C q hp _ (hi i) hxi).mpr h)
    exact mem_iUnion.mpr ⟨ConnectedComponents.mk (⟨x,h⟩ : CutPoint Γ (b)),
      x,⟨hxi,h,rfl⟩,rfl⟩
  · intro hz
    obtain ⟨c,x,⟨hx,hc⟩,rfl⟩ := mem_iUnion.mp hz
    exact ⟨⟨_,(coordinate_interior_iff C (interior_subset hx)).mpr hx,
      hp x (interior_subset hx)⟩, fun i h => hc.1 (mem_iUnion.mpr
        ⟨i,(placed_interior_trace_iff Q C q hp _ (hi i) hx).mp h⟩)⟩

end WP.V5.Local.BorderedSource
