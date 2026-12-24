import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourOppositeOrder

/-! Identify the rounded opposite visit with the existing original
horocycle, ordinary contour time and canonical coherent lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving.Joint

/-- The ordinary horocycle readout at the reflected rounded time retains
exactly the index chosen from the original right-first raw clock. -/
theorem actualFiniteContourLeaf_of_opposite_nearestLeafTime
    (n : ℕ) (t : StrictFiniteTree 0) (s : I) :
    let times := actualOppositeContourLeafTimes n t
    actualFiniteContourLeaf n t (unitInterval.symm (nearestLeafTime times s)) =
      finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t (nearestLeafIndex times s)) := by
  intro times
  let u := nearestLeafTime times s
  have hReverse := nearestLeafIndex_opposite_clock (actualFiniteContourLeafTimes n t) (unitInterval.symm u)
  change nearestLeafIndex times (unitInterval.symm (unitInterval.symm u)) =
    nearestLeafIndex (actualFiniteContourLeafTimes n t) (unitInterval.symm u) at hReverse
  rw [unitInterval.symm_symm,show u = nearestLeafTime times s from rfl,
    nearestLeafIndex_nearestLeafTime] at hReverse
  unfold actualFiniteContourLeaf
  rw [←hReverse]

/-- The quotient distance to the exact selected horocycle is bounded by
the distance to its Borel representative in the actual glued lift.
The canonical coherent lift and the atlas lift give the same physical metric. -/
theorem actualFiniteContourHorocycle_opposite_nearestLeaf_infDist_le
    (F : ClassicalFiniteGeometrySource) (n : ℕ) (t : StrictFiniteTree 0) (s : I) (z : ℍ) :
    let R := F.realize t
    let Γ := (finiteCofiniteGroup F t).val
    let l := finiteStrictLift F t
    let times := actualOppositeContourLeafTimes n t
    let u := unitInterval.symm (nearestLeafTime times s)
    let a := finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t (nearestLeafIndex times s))
    letI : DiscreteTopology l.group := WP.V5.Stage1.CoherentLift.classicalLift_discrete _ Γ.property.2
    letI : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
    let q := WP.Geometry.HyperbolicModel.OrbitSurface.projection R.cusps.lift.group
    Metric.infDist (π z) (actualFiniteContourHorocycle F n t u) ≤ dist (q z) (q a) := by
  intro R Γ l times u a π q
  let : DiscreteTopology l.group := WP.V5.Stage1.CoherentLift.classicalLift_discrete _ Γ.property.2
  let : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
  have ha : actualFiniteContourLeaf n t u = a := actualFiniteContourLeaf_of_opposite_nearestLeafTime n t s
  have haMem : π a ∈ actualFiniteContourHorocycle F n t u := by
    rw [←ha]
    exact ⟨0,rfl⟩
  apply (Metric.infDist_le_dist_of_mem haMem).trans_eq
  have h₀ : dist (π z) (π a) = orbitDistance Γ z a := lift_distance Γ l _ _
  have h₁ : dist (q z) (q a) = orbitDistance Γ z a := lift_distance Γ R.cusps.lift _ _
  exact h₀.trans h₁.symm

end WP.V5.Brownian.BC
