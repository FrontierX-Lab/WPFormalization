import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedWallNeighborhood

/-! Read off the endpoints of any new edge from the actual projected point of its wall. -/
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

include hi hs hd hp

set_option maxHeartbeats 1500000 in
-- Both directions use the same point and the same two lifted sides, also for a loop.
theorem marked_contact_readout (hc : B.surface.domain = univ)
    {m : ℕ} (V : Fin m → Set B.surface.Point)
    (hdis : ∀ i j x, x ∈ V i → x ∈ V j → i = j)
    (hcov : ∀ x, x ∈ cutPieceImage Q β ↔ ∃ j, x ∈ V j)
    (i : Fin r) (e : Fin 2 → Fin m)
    (v : Fin 2 → Vertex Γ (b)) (hne : v 0 ≠ v 1)
    (hwall : ∀ j, (orderedLiftedWall Γ (b) i 1).val ⊆ frontier (componentRegion Γ (b) (v j)) ∧
      V (e j) = D (v j)) :
    ∃ z ∈ B.curves.trace (Q.primitiveProjection (β i)), ∀ a,
      z ∈ closure (V a) ↔ ∃ j, e j = a := by
  let M := orderedLiftedWall Γ (b) i 1
  let x := ((b) i).axis 0
  have hx : x ∈ M.val := ⟨x,mem_range_self 0,one_smul PSL2 x⟩
  have hin : x ∈ U := actual_axis_in_core_interior C (β i) (hi i) (mem_range_self 0)
  have htr {y : ℍ} (hy : y ∈ U) (hyM : y ∈ M.val) :
      (p) y ∈ B.curves.trace (Q.primitiveProjection (β i)) := by
    apply (placed_interior_trace_iff Q C q hp _ (hi i) hy).mpr
    rw [← orderedLiftedWall_projection Γ (b) i 1]
    exact mem_image_of_mem _ hyM
  obtain ⟨O,hO,hxO,hg⟩ := ordered_wall_neighborhood Γ (b) (interior_marked_cut ρ C β hs hd)
    M v hne (fun j => (hwall j).1) hx
  let F := (IsometryEquiv.constSMul q : ℍ ≃ᵢ ℍ).toHomeomorph
  have ho : IsOpenMap (p) := (complete_surface_project_isOpenMap B.surface hc).comp F.isOpenMap
  have hcont : Continuous (p) := by
    have h := quotient_project_lipschitzOn B.surface
    rw [hc] at h
    exact (continuousOn_univ.mp h.continuousOn).comp F.continuous
  refine ⟨(p) x,htr hin hx,?_⟩
  intro a
  constructor
  · intro ha
    obtain ⟨_,⟨y,⟨hyo,hyu⟩,rfl⟩,hy⟩ := mem_closure_iff.mp ha
      ((p) '' (O ∩ U)) (ho _ (hO.inter isOpen_interior)) ⟨x,⟨hxO,hin⟩,rfl⟩
    have hpiece := (hcov ((p) y)).mpr ⟨a,hy⟩
    obtain ⟨j,hj⟩ := hg y hyo (fun h => hpiece.2 i (htr hyu h))
    refine ⟨j,hdis _ _ _ ?_ hy⟩
    rw [(hwall j).2]
    exact ⟨y,⟨hyu,hj⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    rw [(hwall j).2]
    have h : x ∈ closure (U ∩ componentRegion Γ (b) (v j)) :=
      isOpen_interior.inter_closure ⟨hin,((hwall j).1 hx).1⟩
    exact image_closure_subset_closure_image hcont (mem_image_of_mem _ h)

end WP.V5.Local.BorderedSource
