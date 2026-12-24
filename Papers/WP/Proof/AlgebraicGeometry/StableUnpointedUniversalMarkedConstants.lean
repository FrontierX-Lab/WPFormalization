import Papers.WP.Proof.AlgebraicGeometry.ActualProperCurveConstants
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedConnected
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedReduced

/-! Constants of every actual field fibre of the original marked universal curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev q := stableUnpointedUniversalDiagonalProj_toNewPoint F

/-- The actual universal marked fibre has exactly the original field of
constants, read out at its actual universal marking. -/
theorem stableUnpointedUniversalMarkedProjection_constants
    (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ C F) :
    Function.Bijective (WP.Geometry.GroundSections.constants (pullback.snd (q F) v)) := by
  let : IsProper (q F) := stableUnpointedUniversalDiagonalProj_toNewPoint_isProper F
  let hC := stableUnpointedUniversalMarkedProjection_geometricallyConnected F
  let hR := stableUnpointedUniversalMarkedProjection_geometricallyReduced F
  let : GeometricallyConnected (q F) := hC
  let : GeometricallyReduced (q F) := hR
  let : ConnectedSpace ↥(pullback (q F) v) :=
    GeometricallyConnected.geometrically_connectedSpace v _ _ (IsPullback.of_hasPullback _ _)
  let : AlgebraicGeometry.IsReduced (pullback (q F) v) :=
    GeometricallyReduced.geometrically_isReduced v _ _ (IsPullback.of_hasPullback _ _)
  let m := pullback.lift (v ≫ stableUnpointedUniversalCanonicalMark F) (𝟙 _) (by
    rw [Category.assoc, stableUnpointedUniversalCanonicalMark_section, Category.comp_id, Category.id_comp])
  exact actualProperReducedConnected_constants (pullback.snd (q F) v) m (pullback.lift_snd _ _ _)

end WP.AlgebraicGeometry.MarkedCurves
