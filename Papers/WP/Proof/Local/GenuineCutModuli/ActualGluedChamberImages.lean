import Papers.WP.Proof.Local.GenuineCutModuli.ActualInteriorChamberCore
import Papers.WP.Proof.Geometry.ActualIntrinsicCompletion.Presentation
import Papers.WP.Proof.Local.CutTree.Classical

/-! A chamber is projected into the same actual parent, with exact downstairs multiplicity. -/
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

def gluedChamberImage (c : Vertex Γ (b)) : Set B.surface.Point :=
  (p) '' (U ∩ componentRegion Γ (b) c)

local notation "D" => gluedChamberImage ρ Q C β q

include hi hs hd in
theorem glued_chamber_open_connected (hc : B.surface.domain = univ)
    (c : Vertex Γ (b)) : IsOpen (D c) ∧ IsConnected (D c) := by
  have h := quotient_project_lipschitzOn B.surface
  rw [hc] at h
  have hp : Continuous B.surface.project := continuousOn_univ.mp h.continuousOn
  let hq := (IsometryEquiv.constSMul q : ℍ ≃ᵢ ℍ).toHomeomorph
  exact ⟨((complete_surface_project_isOpenMap B.surface hc).comp hq.isOpenMap)
    (U ∩ componentRegion Γ (b) c) (isOpen_interior.inter (componentRegion_isOpen Γ (b) c)),
    (actual_chamber_core_connected ρ C β hi hs hd c).image (p)
      (hp.comp hq.continuous).continuousOn⟩

include hs hd in
theorem glued_chamber_overlap_readout
    (hp : ∀ (x : ℍ) (hx : x ∈ coreDomain (Γ).val.group),
      Q.point (C.point ⟨projection Γ x, ⟨x, hx, rfl⟩⟩) = B.surface.project (q • x))
    (c d : Vertex Γ (b)) :
    ((D c) ∩ (D d)).Nonempty →
      downstairsComponent Γ (b) c = downstairsComponent Γ (b) d := by
  rintro ⟨_,⟨x,⟨hx,hxc⟩,rfl⟩,y,⟨hy,hyd⟩,he⟩
  have hx' := (coordinate_interior_iff C (interior_subset hx)).mpr hx
  have hy' := (coordinate_interior_iff C (interior_subset hy)).mpr hy
  have heq := Q.interior_injective hx' hy'
    ((hp x (interior_subset hx)).trans (he.symm.trans (hp y (interior_subset hy)).symm))
  have hp' : projection Γ x = projection Γ y := congrArg Subtype.val (C.point.injective heq)
  obtain ⟨g,hg⟩ := (projection_eq_iff Γ x y).mp hp'
  refine (CutTree.Classical.downstairs_component_orbit Γ (b) (interior_marked_cut ρ C β hs hd)
    c d).mpr ⟨g,?_⟩
  have h : y ∈ componentRegion Γ (b) (componentAction Γ (b) g c) := by
    rw [componentRegion_move]
    exact ⟨x,hxc,hg⟩
  exact h.2.symm.trans hyd.2

end WP.V5.Local.BorderedSource
