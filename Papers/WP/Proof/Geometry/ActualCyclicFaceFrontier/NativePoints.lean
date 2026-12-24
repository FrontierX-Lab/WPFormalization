import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.NativeFrontier

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical Pointwise
namespace WP.V5.Stage1.CyclicFrontier
open Set _root_.Topology MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open StrongTrace NativeFaces NativeFaceMetric CyclicMetric

/-- The original subgroup inclusion is injective on this true component
image, without assuming a model section or a frontier multiplicity. -/
theorem inclusion_injOn_component_image
    (Γ : Subgroup SL(2,ℝ)) (U : Set (OrbitSurface Γ)) (x : ℍ) :
    InjOn (SubgroupLoops.inclusion (componentGroup Γ U x) Γ (componentGroup_le Γ U x))
      (OrbitSurface.projection (componentGroup Γ U x) ''
        connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x) := by
  rintro p ⟨w,hw,rfl⟩ q ⟨v,hv,rfl⟩ hpq
  exact (component_projection_eq_iff Γ U x w v hw hv).mpr hpq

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

/-- EVERY representative of an actual cover-region frontier point lies
in the TRUE partial core domain. Its original native projection is real,
and is either on the original graph or on the actual physical boundary. -/
theorem actual_frontier_representative_native
    (c : graphFaces B hc l s z hz N hN hNon) (x w : ℍ)
    (hw : OrbitSurface.projection (componentGroup K (J '' graphFaceRegion B hc l s z hz N hN hNon c) x) w ∈
      frontier (OrbitSurface.projection (componentGroup K (J '' graphFaceRegion B hc l s z hz N hN hNon c) x) ''
        connectedComponentIn (OrbitSurface.projection K ⁻¹' (J '' graphFaceRegion B hc l s z hz N hN hNon c)) x)) :
    w ∈ (Q).model.surface.domain ∧
      ((Q).model.surface.project w ∈ nativeGraph B hc l s z hz N hN hNon ∨
        (Q).model.surface.project w ∈ intrinsicBoundary (Q).model) := by
  have h := actual_component_frontier_graph_or_physical_boundary B hc l s z hz N hN hNon c x hw
  change OrbitSurface.projection K w ∈
    J '' nativeGraph B hc l s z hz N hN hNon ∪ frontier (imageDomain K D) at h
  have hwd : w ∈ D := by
    rw [←preimage_imageDomain K D (FiniteCut.pieceDomain_invariant l.group F z)]
    change OrbitSurface.projection K w ∈ imageDomain K D
    rcases h with hG | hP
    · obtain ⟨p,_hp,hpJ⟩ := hG
      rw [←hpJ]
      exact actual_full_orbit_mem_domain B hc l s z hz N hN hNon p
    · exact (frontier_subset_closure.trans_eq
        (imageDomain_closed K D (FiniteCut.pieceDomain_invariant l.group F z)
          (FiniteCut.pieceDomain_closed l.group F z)).closure_eq) hP
  have hnative : w ∈ (Q).model.surface.domain := by
    rw [actual_native_domain B hc l s z hz N hN hNon]
    exact hwd
  refine ⟨hnative,?_⟩
  rcases h with hG | hP
  · left
    obtain ⟨p,hp,hpJ⟩ := hG
    have he : (Q).model.surface.project w = p :=
      (actual_full_orbit_isometry B hc l s z hz N hN hNon).injective
        ((CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon w hnative).trans hpJ.symm)
    exact he.symm ▸ hp
  · right
    have hf : w ∈ frontier D := by
      rw [←preimage_frontier K D (FiniteCut.pieceDomain_invariant l.group F z)]
      exact hP
    refine ⟨w,?_,rfl⟩
    rwa [actual_native_domain B hc l s z hz N hN hNon]

/-- The actual native frontier point does not depend on choosing an H²
representative of its COMPLETE stabilizer-quotient class. -/
theorem actual_frontier_native_projection_unique
    (c : graphFaces B hc l s z hz N hN hNon) (x w v : ℍ)
    (hw : OrbitSurface.projection (componentGroup K (J '' graphFaceRegion B hc l s z hz N hN hNon c) x) w ∈
      frontier (OrbitSurface.projection (componentGroup K (J '' graphFaceRegion B hc l s z hz N hN hNon c) x) ''
        connectedComponentIn (OrbitSurface.projection K ⁻¹' (J '' graphFaceRegion B hc l s z hz N hN hNon c)) x))
    (he : OrbitSurface.projection (componentGroup K (J '' graphFaceRegion B hc l s z hz N hN hNon c) x) w =
      OrbitSurface.projection (componentGroup K (J '' graphFaceRegion B hc l s z hz N hN hNon c) x) v) :
    (Q).model.surface.project w = (Q).model.surface.project v := by
  have hwD := (actual_frontier_representative_native B hc l s z hz N hN hNon c x w hw).1
  have hvD := (actual_frontier_representative_native B hc l s z hz N hN hNon c x v (he ▸ hw)).1
  apply (actual_full_orbit_isometry B hc l s z hz N hN hNon).injective
  rw [CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon w hwD,
    CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon v hvD]
  exact congrArg (SubgroupLoops.inclusion _ K
    (componentGroup_le K (J '' graphFaceRegion B hc l s z hz N hN hNon c) x)) he

end WP.V5.Stage1.CyclicFrontier
