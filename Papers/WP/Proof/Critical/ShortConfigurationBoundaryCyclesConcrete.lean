import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCycles
import Papers.WP.Proof.Topology.FiniteCyclicInterval

/-!
# Boundary cycle parametrization using proved finite cyclic gluing

These entry points instantiate the existing boundary cycle construction with
`WP.Topology.FiniteCyclicInterval.classics`. They require no unproved cyclic
interval gluing parameter. The embedded network and rotation remain the same
mathematical inputs as in the original generic construction; this does not
construct a hyperbolic surface or a regular neighborhood.
-/

noncomputable section
universe u v

namespace WP.Critical.ShortConfiguration
open WP.External.ShortLoopStraighteningGeometry

variable {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u, v} X) (R : NetworkRotation N)

/-- The actual circle parametrization of a boundary cycle, with finite cyclic
gluing supplied by a proved implementation. -/
def canonicalCycleCircleHomeomorph (c : R.BoundaryCycle N) :
    LoopCircle ≃ₜ BoundaryCycleSpace N R c :=
  cycleCircleHomeomorph N R WP.Topology.FiniteCyclicInterval.classics c

/-- The corresponding map into the original boundary walk quotient. -/
def canonicalCycleCircleMap (c : R.BoundaryCycle N) :
    C(LoopCircle, BoundaryWalkSpace N R) :=
  cycleCircleMap N R WP.Topology.FiniteCyclicInterval.classics c

theorem canonicalCycleCircleMap_injective (c : R.BoundaryCycle N) :
    Function.Injective (canonicalCycleCircleMap N R c) :=
  cycleCircleMap_injective N R WP.Topology.FiniteCyclicInterval.classics c

/-- The original, exact segment formula after discharge of the external gluing
parameter. -/
theorem canonicalCycleCircleMap_segment (c : R.BoundaryCycle N)
    (j : Fin (R.cycleDarts N c).card) (s : unitInterval) :
    canonicalCycleCircleMap N R c (Quot.mk _ (cycleSegmentParameter N R c j s)) =
      Quot.mk _ ((cycleDartEquiv N R c j).val, s) :=
  cycleCircleMap_segment N R WP.Topology.FiniteCyclicInterval.classics c j s

/-- The concrete closed loop associated to a boundary cycle. -/
def canonicalCycleClosedLoop (c : R.BoundaryCycle N) :
    ClosedLoop (BoundaryWalkSpace N R) :=
  cycleClosedLoop N R WP.Topology.FiniteCyclicInterval.classics c

theorem canonicalCycleClosedLoop_simple (c : R.BoundaryCycle N) :
    (canonicalCycleClosedLoop N R c).Simple :=
  cycleClosedLoop_simple N R WP.Topology.FiniteCyclicInterval.classics c

theorem canonicalCycleClosedLoop_segment (c : R.BoundaryCycle N)
    (j : Fin (R.cycleDarts N c).card) (s : unitInterval) :
    (canonicalCycleClosedLoop N R c).map (cycleSegmentParameter N R c j s) =
      Quot.mk _ ((cycleDartEquiv N R c j).val, s) :=
  cycleClosedLoop_segment N R WP.Topology.FiniteCyclicInterval.classics c j s

theorem canonicalCycleClosedLoop_trace (c : R.BoundaryCycle N) :
    (canonicalCycleClosedLoop N R c).trace = {z | boundaryWalkCycle N R z = c} :=
  cycleClosedLoop_trace N R WP.Topology.FiniteCyclicInterval.classics c

theorem canonicalCycleClosedLoop_traces_cover :
    (⋃ c, (canonicalCycleClosedLoop N R c).trace) = Set.univ :=
  cycleClosedLoop_traces_cover N R WP.Topology.FiniteCyclicInterval.classics

end WP.Critical.ShortConfiguration
