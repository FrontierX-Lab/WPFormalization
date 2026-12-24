import Papers.WP.Proof.Geometry.ActualCoreFunnelImages
import Papers.WP.Proof.Topology.ActualMarkedBoundaryPrimitiveClass

/-! The physical marks of the actual compact cut index the literal closed
funnels in the complete target quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge Axial Classification FiniteCut PhysicalCuspLabels
open WP.External.HyperbolicPacking

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary D C
local notation "J" => ConnectedComponents B
local notation "A" => markedBoundaryPrimitiveAxis Δ F hs hd z hz
local notation "π" => OrbitSurface.projection D
local notation "hI" => pieceDomain_invariant Δ F z
local notation "hC" => pieceDomain_closed Δ F z
local notation "hConv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hGeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)

/-- The primitive marked physical period determines its entire exact
frontier wall in the original upstairs convex domain. -/
def markedTargetFunnelWall (j : J) : BoundaryWall C := by
  let u := A j
  let γ : D := (deckEquiv D).symm u.deck
  have hDeck : u.deck = deckEquiv D γ := ((deckEquiv D).apply_symm_apply u.deck).symm
  have hγ := representedAxis_hyperbolic D u γ hDeck
  exact ⟨range u.axis,⟨conjugator γ hγ,(representedAxis_range_eq D u γ hγ hDeck).symm,
    markedBoundaryPrimitiveAxis_range Δ F hs hd z hz j⟩⟩

local notation "W" => markedTargetFunnelWall Δ F hs hd z hz

/-- The actual closed funnel selected by a physical compact-core mark. -/
def markedTargetFunnel (j : J) : Set (OrbitSurface D) :=
  π '' closure (wallOutside C z hZ (W j))

theorem markedTargetFunnel_isClosed (j : J) : IsClosed (markedTargetFunnel Δ F hs hd z hz j) :=
  projected_closed_wallOutside_isClosed D C hI hConv z hZ hC hGeo (W j)

private theorem marked_boundary_axis_projection (j : J) (t : ℝ) :
    ∃ p : B, ConnectedComponents.mk p = j ∧ p.val.val = π ((A j).axis t) := by
  let p := physicalCircleSumMap Δ F hs hd z hz
    ⟨j,(t : AddCircle (physicalPeriod Δ F hs hd z hz j))⟩
  exact ⟨p,physicalCircleSumMap_component Δ F hs hd z hz _,
    physicalCircle_parameter Δ F hs hd z hz j t⟩

private theorem exists_marked_boundary_axis_projection (p : B) :
    ∃ j : J, ∃ t : ℝ, p.val.val = π ((A j).axis t) := by
  obtain ⟨⟨j,u⟩,hu⟩ := (physicalCircleSumMap_bijective Δ F hs hd z hz).2 p
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨j,t,?_⟩
  rw [← hu]
  exact physicalCircle_parameter Δ F hs hd z hz j t

/-- Distinct literal physical marks give disjoint full closed ends in
the same complete original quotient. -/
theorem markedTargetFunnel_pairwise_disjoint :
    Pairwise (fun i j => Disjoint
      (markedTargetFunnel Δ F hs hd z hz i) (markedTargetFunnel Δ F hs hd z hz j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨g,hg⟩ := wallTranslate_of_projected_closed_wallOutside_meet D C hI hConv z hZ hC hGeo
    (W i) (W j) ⟨x,hx,hy⟩
  have hPoint : (g : SL(2, ℝ)) • (A i).axis 0 ∈ range (A j).axis := by
    change _ ∈ (W j).val
    rw [←hg]
    exact mem_image_of_mem _ (mem_range_self 0)
  obtain ⟨s,hs'⟩ := hPoint
  obtain ⟨p,hpi,hp⟩ := marked_boundary_axis_projection Δ F hs hd z hz i 0
  obtain ⟨q,hqj,hq⟩ := marked_boundary_axis_projection Δ F hs hd z hz j s
  have hpq : p = q := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hp,hq,hs']
    exact (OrbitSurface.projection_smul D g ((A i).axis 0)).symm
  exact hij (hpi.symm.trans ((congrArg ConnectedComponents.mk hpq).trans hqj))

/-- Each point of the original complete quotient off the convex core lies
in the closed funnel of a genuine physical compact-core mark. -/
theorem markedTargetFunnel_covers_outside {x : OrbitSurface D}
    (hx : x ∉ imageDomain D C) :
    ∃ j : J, x ∈ markedTargetFunnel Δ F hs hd z hz j := by
  obtain ⟨y,rfl⟩ := OrbitSurface.projection_surjective D x
  have hy : y ∉ C := fun hy => hx (mem_image_of_mem _ hy)
  obtain ⟨i,hi⟩ := outside_covered_by_walls C hC hGeo z hZ y hy
  obtain ⟨S,hS,hSF⟩ := i.property
  let w := conjugateAxis S 0
  have hw : w ∈ i.val := hS ▸ mem_range_self 0
  have hwF : π w ∈ frontier (imageDomain D C) := by
    change w ∈ π ⁻¹' frontier (imageDomain D C)
    rw [preimage_frontier D C hI]
    exact hSF hw
  let p : B := ⟨⟨π w,(imageDomain_closed D C hI hC).frontier_subset hwF⟩,hwF⟩
  obtain ⟨j,t,ht⟩ := exists_marked_boundary_axis_projection Δ F hs hd z hz p
  have hwi : π w ∈ π '' closure (wallOutside C z hZ i) :=
    ⟨w,(closure_wallOutside C z hZ i).symm ▸ Or.inr hw,rfl⟩
  have hwj : π w ∈ π '' closure (wallOutside C z hZ (W j)) :=
    ⟨(A j).axis t,(closure_wallOutside C z hZ (W j)).symm ▸ Or.inr (mem_range_self t),ht.symm⟩
  have hEq := projected_closed_wallOutside_eq_of_meet D C hI hConv z hZ hC hGeo i (W j)
    ⟨π w,hwi,hwj⟩
  refine ⟨j,?_⟩
  change π y ∈ π '' closure (wallOutside C z hZ (W j))
  rw [←hEq]
  exact mem_image_of_mem _ (subset_closure hi)

end WP.V5.Local.MarkedReference
