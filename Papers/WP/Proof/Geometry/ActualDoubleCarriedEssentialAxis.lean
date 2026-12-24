import Papers.WP.Proof.Geometry.ActualDoubleClosedCarrier
import Papers.WP.Proof.Geometry.ActualCoreLoopPrimitive.NativeAxis
import Papers.WP.Proof.Geometry.ActualEvenPrimitiveAxes
import Papers.WP.Proof.Geometry.SourceLoopStraightening.Primitive
import Papers.WP.Proof.Geometry.SourceLoopStraightening.Whole
import Papers.WP.Proof.Critical.ShortConfigurationRecordingEssentialBoundary

/-! The essential frontier represents an actual primitive axis inside the
same closed chamber of the original geometric double. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open PrimitiveAxisBridge CompleteFiniteType
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking
open WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.CoreLoopPrimitive
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.SourceLoops

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
variable (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C)
variable (hConv : GeodesicallyConvex C) (hGeo : LocallyGeodesicBoundary C)
variable (o : ℍ) (ho : o ∈ interior C)

local notation "E" => wallEvenSL Γ C o ho
local notation "hGE" => wallEvenSL_contains Γ C o ho

section

include hInv hClosed hConv hGeo

set_option maxHeartbeats 1350000 in
-- The same lifted frontier circle is compared in all three actual orbit quotients.
/-- A genuine essential doubled frontier class carried in the matrix
subgroup of the original chamber is represented by an original primitive
axis in the closed chamber, with its literal doubled class preserved. -/
theorem actual_double_carried_essential_axis :
    letI : DiscreteTopology E := wallEvenSL_discrete Γ C hInv hClosed hConv hGeo o ho
    letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hInv hClosed hConv hGeo o ho
    ∀ (hFinite : OrbitSurface.area E univ ≠ ⊤)
      (N : EmbeddedNetwork.{0, 0} (OrbitSurface E)) (D : NeighborhoodData N),
      ∀ [PathConnectedSpace D.region] [LocallyPathConnectedSpace D.region]
        (z : ℍ) (hzD : OrbitSurface.projection E z ∈ D.region),
      let B := completeBorderedGeometry E hFinite
      let l := completeBorderedGeometry_originalMatrixLift E hFinite
      let H := carrierSubgroup B.surface rfl l D.region z hzD
      H ≤ Γ → ∀ b ∈ essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics rfl
        (sourceLoopStraightening B rfl l),
      ∃ v : PrimitiveAxis (DeckGroup Γ) C,
        Classes.classOf E (promoteClosedCutAxis Γ C hInv hClosed hConv hGeo o ho
          (forgetAxis Γ C v)) = primitiveEquiv B.surface rfl B.curves l b := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hInv hClosed hConv hGeo o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hInv hClosed hConv hGeo o ho
  intro hFinite N D _ _ z hzD B l H hIncl b hb
  classical
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let CY := WP.Topology.FiniteCyclicInterval.classics
  let L := sourceLoopStraightening B rfl l
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hb
  let b := straightenedLoop B rfl L (essentialFrontier B N D CY)
    (essentialFrontier_simple B N D CY) (essentialFrontier_positive B N D CY) e
  let Hle := carrierSubgroup_le B.surface rfl l D.region z hzD
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H E Hle
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H E Hle
  obtain ⟨f,_,hFactor,_,_⟩ := carrier_lift_to_own_subgroup B.surface rfl l D.region z hzD
  let walk := cycleClosedLoop N D.rotation CY e.val
  let u : ClosedLoop D.region :=
    {map := ⟨fun t => (D.boundaryHomeo (walk.map t)).val,by fun_prop⟩
     closed := congrArg (fun p => (D.boundaryHomeo p).val) walk.closed}
  let fΓ := (SubgroupLoops.inclusion H Γ hIncl).comp f
  let v := ClosedLoop.postcompose u fΓ
  have hComp (q : OrbitSurface H) : SubgroupLoops.inclusion Γ E hGE
      (SubgroupLoops.inclusion H Γ hIncl q) = SubgroupLoops.inclusion H E Hle q := by
    obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective H q
    rw [SubgroupLoops.inclusion_projection,SubgroupLoops.inclusion_projection,
      SubgroupLoops.inclusion_projection]
  have hLift : ClosedLoop.postcompose v (SubgroupLoops.inclusion Γ E hGE) =
      mapLoop (sourceIsometry B.surface rfl l).symm (frontierCycle B N D CY e.val) := by
    apply ClosedLoop.ext_map
    ext t
    exact (hComp (f (u.map t))).trans (ContinuousMap.congr_fun hFactor (u.map t))
  have hClass := straightenedLoop_class B rfl L (essentialFrontier B N D CY)
    (essentialFrontier_simple B N D CY) (essentialFrontier_positive B N D CY) e
  have hF := mapLoop_unoriented (sourceIsometry B.surface rfl l).symm
    (ClosedLoop.unoriented_symm hClass)
  change (mapLoop (sourceIsometry B.surface rfl l).symm
    (frontierCycle B N D CY e.val)).UnorientedFreelyHomotopic
      (mapLoop (sourceIsometry B.surface rfl l).symm (primitiveLoop B b)) at hF
  rw [← hLift,pull_source_primitiveLoop] at hF
  let w := axisToSL B.surface l (B.curves.representative b)
  obtain ⟨v',_,hRelation⟩ := exists_native_primitive_loop_in_domain Γ E hGE
    C hInv hClosed hConv ⟨o,interior_subset ho⟩ v w hF
  refine ⟨v',?_⟩
  change Classes.classOf E (promoteClosedCutAxis Γ C hInv hClosed hConv hGeo o ho
    (forgetAxis Γ C v')) = Classes.classOf E w
  apply (Classes.class_eq_iff E _ _).mpr
  apply Classes.relation_symm E
  obtain ⟨d,hRel | hRel⟩ := hRelation
  · refine ⟨deckEquiv E d,Or.inl ?_⟩
    rw [(promoteClosedCutAxis_data Γ C hInv hClosed hConv hGeo o ho (forgetAxis Γ C v')).2.2]
    change deckEquiv E (Subgroup.inclusion hGE ((deckEquiv Γ).symm v'.deck)) = _
    simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply] using congrArg (deckEquiv E) hRel
  · refine ⟨deckEquiv E d,Or.inr ?_⟩
    rw [(promoteClosedCutAxis_data Γ C hInv hClosed hConv hGeo o ho (forgetAxis Γ C v')).2.2]
    change deckEquiv E (Subgroup.inclusion hGE ((deckEquiv Γ).symm v'.deck)) = _
    simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply] using congrArg (deckEquiv E) hRel

end

end WP.Geometry.HyperbolicModel.ConvexDomain
