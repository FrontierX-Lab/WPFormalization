import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionProjSurjective
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualProjConnectedFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedConnectedFibreComposition

/-! The actual universal one-point expansion has geometrically connected fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev W := pullback (p F) (p F)
private abbrev σ := pullback.diagonal (p F)
private abbrev q := pullback.snd (p F) (p F)
private abbrev c := stableUnpointedUniversalDiagonalProj_toProduct F

local instance actualUniversalMarkConnectedProper : IsProper (p F) := F.prestable.proper
local instance actualUniversalMarkConnectedBaseNoeth : IsLocallyNoetherian (C F) :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance actualUniversalMarkConnectedProductNoeth : IsLocallyNoetherian (W F) :=
  LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance actualUniversalMarkConnectedProductSeparated : (W F).IsSeparated := by
  constructor
  have h : IsSeparated ((q F ≫ p F) ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h

/-- The original contraction is surjective over the entire Cartesian double. -/
theorem stableUnpointedUniversalMarkedContraction_surjective : Surjective (c F) := by
  let G := cartesianStableFamily F (p F)
  let : GeometricallyConnected (q F) := G.prestable.connected
  let : IsClosedImmersion (σ F) := inferInstanceAs (IsClosedImmersion (pullback.diagonal (p F)))
  have hDim (x : C F) : topologicalKrullDim ↥((q F).fiber x) = 1 :=
    (G.prestable.geometricFibres (Scheme.residueField (C F) x) ((C F).fromSpecResidueField x)).dimension
  exact actualCurveSectionProj_surjective (q F) (σ F) (pullback.diagonal_snd (p F)) hDim

/-- The actual contraction has geometrically connected fibres given by its
nonempty field projectivizations. -/
theorem stableUnpointedUniversalMarkedContraction_geometricallyConnected : GeometricallyConnected (c F) := by
  let : Surjective (actualIdealDualRelativeProj_toBase (σ F).ker) :=
    stableUnpointedUniversalMarkedContraction_surjective F
  exact actualIdealDualRelativeProj_geometricallyConnected_of_surjective (σ F).ker

/-- The whole literal expanded one-point curve is geometrically connected over
the same actual original point base. -/
theorem stableUnpointedUniversalMarkedProjection_geometricallyConnected :
    GeometricallyConnected (stableUnpointedUniversalDiagonalProj_toNewPoint F) := by
  let G := cartesianStableFamily F (p F)
  let : GeometricallyConnected (q F) := G.prestable.connected
  let : GeometricallyConnected (c F) := stableUnpointedUniversalMarkedContraction_geometricallyConnected F
  let : IsProper (c F) := actualMarkedIdealDualRelativeProj_toBase_isProper (σ F)
  exact actualGeometricallyConnected_comp_of_universallyClosed (c F) (q F)

end WP.AlgebraicGeometry.MarkedCurves
