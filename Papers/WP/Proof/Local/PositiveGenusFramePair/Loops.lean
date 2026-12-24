import Papers.WP.Proof.Local.PositiveGenusFramePair.Axes
import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.NativeReframing
import Papers.WP.Proof.Local.ConformalWitness.Neighborhoods.NativeLift

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.FramePair
open WP.V5.Stage1 WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.RootedGeodesics
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Task2.CriticalMoving.Joint
variable (Gamma : SurfaceGroup) (x : PSL2) (l : SL2Lift (Deck Gamma))
  (m : SL2Lift (Deck (reframedSurface Gamma x)))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]

/-- The whole original primitive loop commutes with actual reframing,
pointwise on EVERY unit-interval parameter, with the same physical period. -/
theorem frameAxis_primitiveLoop_map (u : PrimitiveAxis (DeckGroup m.group) univ) :
    letI := nativeMetric Gamma
    letI := nativeMetric (reframedSurface Gamma x)
    SourceLoops.mapLoop (nativeLiftIsometry Gamma l)
      (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group (frameAxis Gamma x l m u))=
    SourceLoops.mapLoop (nativeReframe Gamma x).symm
      (SourceLoops.mapLoop (nativeLiftIsometry (reframedSurface Gamma x) m)
        (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop m.group u)) := by
  let := nativeMetric Gamma
  let := nativeMetric (reframedSurface Gamma x)
  apply WP.Critical.ShortConfiguration.ClosedLoop.ext_map
  ext t
  change nativeLiftIsometry Gamma l
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (x • u.axis ((t:ℝ)*u.period)))=
    (nativeReframe Gamma x).symm
      (nativeLiftIsometry (reframedSurface Gamma x) m
        (WP.Geometry.HyperbolicModel.OrbitSurface.projection m.group (u.axis ((t:ℝ)*u.period))))
  rw [nativeLift_projection,nativeLift_projection,nativeReframe_symm_projection]

end WP.V5.Local.FramePair
