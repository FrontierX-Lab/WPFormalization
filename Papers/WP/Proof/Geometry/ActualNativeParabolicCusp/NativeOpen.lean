import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.CylinderOpen

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NativeCusp
open Set _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open StrongTrace NativeFaces NativeFaceMetric

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "D" => FiniteCut.pieceDomain l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The boundaryless SOURCE cylinder is actually open in the complete
quotient, and lies in the TRUE core interior. No metric/area model or
end-holonomy conclusion is inferred from its homeomorphism. -/
theorem actual_cusp_cylinder_open_interior (C : Set (Q).model.surface.Point)
    (e : (LoopCircle × ℝ) ≃ₜ C) :
    IsOpenMap (fun p : C => J p.val) ∧ IsOpen (J '' C) ∧ C ⊆ intrinsicInterior (Q).model := by
  let : ChartedSpace (ℝ × ℝ) ℂ := Complex.equivRealProdCLM.symm.toHomeomorph.chartedSpace
  let : ChartedSpace (ℝ × ℝ) (OrbitSurface K) := ChartedSpace.comp (ℝ × ℝ) ℂ (OrbitSurface K)
  let i : C → OrbitSurface K := fun p => J p.val
  have ho : IsOpenMap i := cylinder_inclusion_isOpenMap e i
    ((J).continuous.comp continuous_subtype_val)
    ((actual_full_orbit_isometry B hc l s z hz N hN hNon).injective.comp Subtype.val_injective)
  have hr : range i = J '' C := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩;exact ⟨q.val,q.property,rfl⟩
    · rintro ⟨q,hq,rfl⟩;exact ⟨⟨q,hq⟩,rfl⟩
  have hU : IsOpen (J '' C) := by simpa only [image_univ,hr] using ho univ isOpen_univ
  have hUI : J '' C ⊆ interior (imageDomain K D) := interior_maximal (by
    rintro p ⟨q,_hq,rfl⟩
    exact actual_full_orbit_mem_domain B hc l s z hz N hN hNon q) hU
  refine ⟨ho,hU,?_⟩
  intro p hp
  have hi : p ∈ J ⁻¹' interior (imageDomain K D) := hUI ⟨p,hp,rfl⟩
  rwa [RNRegion.actualFullOrbitMap_preimage_interior B hc l s z hz N hN hNon] at hi

end WP.V5.Stage1.NativeCusp
