import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalCanonicalMark
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionProjReduced

/-! Geometric reducedness of the actual universal marked projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev W := pullback (p F) (p F)
private abbrev σ := pullback.diagonal (p F)
private abbrev q := pullback.snd (p F) (p F)
private abbrev q' := stableUnpointedUniversalDiagonalProj_toNewPoint F

local instance actualUniversalReducedOldProper : IsProper (p F) := F.prestable.proper
local instance actualUniversalReducedBaseNoetherian : IsLocallyNoetherian (C F) :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance actualUniversalReducedDoubleNoetherian : IsLocallyNoetherian (W F) :=
  LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance actualUniversalReducedBaseSeparated : (C F).IsSeparated := by
  constructor
  have h : IsSeparated (p F ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h
local instance actualUniversalReducedDoubleSeparated : (W F).IsSeparated := by
  constructor
  have h : IsSeparated (q F ≫ terminal.from (C F)) := inferInstance
  rwa [terminal.comp_from] at h

/-- The actual universal marked curve is geometrically reduced over the original parameter
scheme of choices of a point. -/
theorem stableUnpointedUniversalMarkedProjection_geometricallyReduced : GeometricallyReduced (q' F) := by
  let G := cartesianStableFamily F (p F)
  let : Flat (q F) := G.prestable.flat
  have hNodal : ∀ (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ C F),
      AtWorstNodal (pullback.snd (q F) v) := by
    intro K _ v
    exact (G.prestable.geometricFibres K v).nodal
  exact actualNodalSectionProj_geometricallyReduced (q F) (σ F) (pullback.diagonal_snd (p F)) hNodal

end WP.AlgebraicGeometry.MarkedCurves
