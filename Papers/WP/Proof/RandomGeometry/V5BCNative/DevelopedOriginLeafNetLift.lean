import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualProjectionLift
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCuspDepthJoint

/-! Read the native finite net in the exact canonical lift used by the
compact and full-area finite Gromov limits. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw WPQStarClassCoupling
open WP.V5.Brownian WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType

/-- Using the same physical leaf representative, a uniform native
retained-core net is a net in the canonical realized finite source. -/
theorem actualFiniteContourLeaf_net_of_atlas_depth_zero
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (B : ℝ) :
    let R := F.realize t
    let Γ := (finiteCofiniteGroup F t).val
    let l := finiteStrictLift F t
    let Δ := R.cusps.lift.group
    letI : DiscreteTopology Δ := R.cusps.discrete
    letI : DiscreteTopology l.group := WP.V5.Stage1.CoherentLift.classicalLift_discrete _ Γ.property.2
    letI : IsCancelSMul l.group ℍ := WP.V5.Stage1.CoherentLift.classicalLift_free _ Γ.property.2
    letI : Finite (ParabolicCuspClass l.group) :=
      finite_parabolicCuspClass _ (finiteStrictLift_area_ne_top F t)
    letI : Fintype (ParabolicCuspClass l.group) := Fintype.ofFinite _
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
    let q := WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
    (∀ z : ℍ, finiteOriginUnitCuspDepth F t z = 0 →
      ∃ j : Fin (t.val.1.numLeaves+1),
        dist (q z) (q (finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t j))) ≤ B) →
    ∀ x ∈ range (originalSphereUnitCuspProjection l.group), ∃ s : I,
      dist x (π (actualFiniteContourLeaf t.val.1.numLeaves t s)) ≤ B := by
  intro R Γ l Δ π q hNet x hx
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let : DiscreteTopology l.group := WP.V5.Stage1.CoherentLift.classicalLift_discrete _ Γ.property.2
  let : IsCancelSMul l.group ℍ := WP.V5.Stage1.CoherentLift.classicalLift_free _ Γ.property.2
  let : Finite (ParabolicCuspClass l.group) := finite_parabolicCuspClass _ (finiteStrictLift_area_ne_top F t)
  let : Fintype (ParabolicCuspClass l.group) := Fintype.ofFinite _
  have hArea : WP.Geometry.HyperbolicModel.OrbitSurface.area Δ univ ≠ ⊤ := by
    have hMP := WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Γ R.cusps.lift
    have h := hMP.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ] at h
    exact h.symm ▸ (finiteCofiniteGroup F t).property.2
  let : Finite (ParabolicCuspClass Δ) := finite_parabolicCuspClass _ hArea
  let : Fintype (ParabolicCuspClass Δ) := Fintype.ofFinite _
  obtain ⟨z,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group x
  have hz := original_sphere_unit_cusp_depth_eq_of_coherent_lifts Γ R.cusps.lift l z
  change finiteOriginUnitCuspDepth F t z = dist (π z) (originalSphereUnitCuspProjection l.group (π z)) at hz
  rw [original_sphere_unit_cusp_projection_fixes_range l.group (π z) hx,dist_self] at hz
  obtain ⟨j,hNear⟩ := hNet z hz
  obtain ⟨v,hv,hAddr⟩ := finitePhysicalLeafAddressAt_leaf t j
  obtain ⟨s,hs⟩ := actualFiniteContourLeaf_range t.val.1.numLeaves t rfl v hv
  let a := finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t j)
  have hA : actualFiniteContourLeaf t.val.1.numLeaves t s = a := by
    rwa [hAddr] at hs
  refine ⟨s,?_⟩
  rw [hA]
  exact ((lift_distance Γ l (π z) (π a)).trans (lift_distance Γ R.cusps.lift (q z) (q a)).symm).trans_le hNear

end WP.V5.Brownian.BC
