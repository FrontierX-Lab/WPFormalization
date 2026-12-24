import Papers.WP.Proof.Geometry.SourceLoopStraightening.Transport
import Papers.WP.Proof.Geometry.CoherentSL.Primitive

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SourceLoops
open Set WP.External.ShortLoopStraighteningGeometry
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free B.surface l

local notation "E" => WP.V5.Stage1.CoherentLift.sourceIsometry B.surface hc l

/-- Raw primitive axes, periods and quotient projection are literally the same
under the given lift. No chosen-axis phase needs to be fixed. -/
theorem source_primitiveLoop_eq (γ : B.curves.Primitive) :
    mapLoop E (FreeLoops.primitiveLoop l.group
      (WP.V5.Stage1.CoherentLift.axisToSL B.surface l (B.curves.representative γ))) =
      primitiveLoop B γ := by
  apply ClosedLoop.ext_map
  ext t
  rfl

theorem pull_source_primitiveLoop (γ : B.curves.Primitive) :
    mapLoop (E).symm (primitiveLoop B γ) =
      FreeLoops.primitiveLoop l.group
        (WP.V5.Stage1.CoherentLift.axisToSL B.surface l (B.curves.representative γ)) := by
  rw [← source_primitiveLoop_eq B hc l γ, mapLoop_symm_mapLoop]

include hc l

/-- Exact primitive free-class identity in the ORIGINAL source catalogue. -/
theorem source_primitiveLoop_unoriented_iff (γ δ : B.curves.Primitive) :
    (primitiveLoop B γ).UnorientedFreelyHomotopic (primitiveLoop B δ) ↔ γ = δ := by
  constructor
  · intro h
    have hp := mapLoop_unoriented (E).symm h
    rw [pull_source_primitiveLoop, pull_source_primitiveLoop] at hp
    have heq := (FreeLoops.primitiveLoop_unorientedFreelyHomotopic_iff l.group _ _).mp hp
    exact (WP.V5.Stage1.CoherentLift.primitiveEquiv B.surface hc B.curves l).injective heq
  · rintro rfl
    exact ClosedLoop.unoriented_refl _

end WP.V5.Stage1.SourceLoops
