import Papers.WP.Proof.Local.BorderedSource.ReferenceRootCuff
import Papers.WP.Proof.Local.HullComponents.Closure
import Papers.WP.Proof.Local.Complement.AxisContainment
import Papers.WP.Proof.Local.GenuineCutModuli.ActualAllOrderedEdges

/-! The whole inherited boundary axis touches the chamber fixed by that label. -/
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

include hi hs hd

theorem fixed_peripheral_axis_contact (hc : B.surface.domain = univ)
    (j : Fin n) (hj : 0 < L j) (v : Vertex Γ (b))
    (hv : componentAction Γ (b) (markedReferenceDeckEquiv ρ (P.generator j)) v = v) :
    (p) '' axisSet (ρ.val.hom (P.generator j)) ⊆ closure (D v) := by
  rintro _ ⟨x,hx,rfl⟩
  have hfr := ρ.property.boundary_frontier j hj hx
  have hopen : x ∈ cutOpen Γ (b) := by
    intro hh
    obtain ⟨i,hi'⟩ := mem_iUnion.mp (show projection Γ x ∈ downstairsCut Γ (b) from hh)
    exact marked_frontier_in_singletonCutOpen C (β i) (hi i) hfr
      (mem_iUnion.mpr ⟨0,hi'⟩)
  have hcl := WP.V5.Local.Complement.stabilizer_axis_in_closure Γ (b)
    (interior_marked_cut ρ C β hs hd) v (markedReferenceDeckEquiv ρ (P.generator j))
    ((mem_componentStabilizer_iff _ _ _ _).mpr hv) (ρ.property.boundary_axial j hj) hx
  let w := ConnectedComponents.mk (⟨x,hopen⟩ : CutPoint Γ (b))
  have hw : x ∈ componentRegion Γ (b) w := ⟨hopen,rfl⟩
  obtain ⟨y,⟨_,hw'⟩,_,hv'⟩ := mem_closure_iff.mp hcl _ (componentRegion_isOpen _ _ w) hw
  have hvx : x ∈ componentRegion Γ (b) v := ⟨hopen,hw'.symm.trans hv'⟩
  have hu : x ∈ closure U := by
    have hU : closure U = coreDomain (Deck Γ) :=
      HullComponents.closure_interior_eq_of_closed_convex _ (coreDomain_closed _)
        (coreDomain_convex _) ρ.property.core_interior_nonempty
    rw [hU]
    exact (coreDomain_closed (Deck Γ)).closure_subset hfr.1
  have hm : x ∈ closure (U ∩ componentRegion Γ (b) v) :=
    (componentRegion_isOpen Γ (b) v).closure_inter ⟨hu,hvx⟩
  have hcont : Continuous (p) := by
    have h := quotient_project_lipschitzOn B.surface
    rw [hc] at h
    exact (continuousOn_univ.mp h.continuousOn).comp (isometry_smul ℍ q).continuous
  exact image_closure_subset_closure_image hcont (mem_image_of_mem _ hm)

end WP.V5.Local.BorderedSource
