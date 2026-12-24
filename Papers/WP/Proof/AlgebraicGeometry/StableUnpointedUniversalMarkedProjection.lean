import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalCanonicalMark
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionProjFlat

/-! Properness, flatness and finite presentation of the actual universal marked projection. -/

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

local instance actualUniversalMarkedOldProper : IsProper (p F) := F.prestable.proper
local instance actualUniversalMarkedBaseNoetherian : IsLocallyNoetherian (C F) :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance actualUniversalMarkedDoubleNoetherian : IsLocallyNoetherian (W F) :=
  LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance actualUniversalMarkedBaseSeparated : (C F).IsSeparated := by
  constructor
  have h : IsSeparated (p F ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h
local instance actualUniversalMarkedDoubleSeparated : (W F).IsSeparated := by
  constructor
  have h : IsSeparated (q F ≫ terminal.from (C F)) := inferInstance
  rwa [terminal.comp_from] at h

/-- The actual universal marked curve is flat over the original parameter
scheme of choices of a point. -/
theorem stableUnpointedUniversalMarkedProjection_flat : Flat (q' F) := by
  let G := cartesianStableFamily F (p F)
  let : Flat (q F) := G.prestable.flat
  let : IsClosedImmersion (σ F) := inferInstanceAs (IsClosedImmersion (pullback.diagonal (p F)))
  have hNodal : ∀ (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ C F),
      AtWorstNodal (pullback.snd (q F) v) := by
    intro K _ v
    exact (G.prestable.geometricFibres K v).nodal
  exact actualNodalSectionProj_flat (q F) (σ F) (pullback.diagonal_snd (p F)) hNodal

/-- The actual universal marked projection is locally of finite presentation
on the same original locally Noetherian base. -/
theorem stableUnpointedUniversalMarkedProjection_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (q' F) := by
  let : IsProper (q' F) := stableUnpointedUniversalDiagonalProj_toNewPoint_isProper F
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
