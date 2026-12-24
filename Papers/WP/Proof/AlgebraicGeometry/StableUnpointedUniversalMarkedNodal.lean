import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalCanonicalMark
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionProjNodal

/-! Geometric nodality of the actual universal marked projection. -/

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

local instance actualUniversalNodalOldProper : IsProper (p F) := F.prestable.proper
local instance actualUniversalNodalBaseNoetherian : IsLocallyNoetherian (C F) :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance actualUniversalNodalDoubleNoetherian : IsLocallyNoetherian (W F) :=
  LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance actualUniversalNodalBaseSeparated : (C F).IsSeparated := by
  constructor
  have h : IsSeparated (p F ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h
local instance actualUniversalNodalDoubleSeparated : (W F).IsSeparated := by
  constructor
  have h : IsSeparated (q F ≫ terminal.from (C F)) := inferInstance
  rwa [terminal.comp_from] at h

/-- The actual universal marked curve has nodal fibres over the original parameter
scheme of choices of a point. -/
theorem stableUnpointedUniversalMarkedProjection_atWorstNodal
    (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ C F) :
    AtWorstNodal (pullback.snd (q' F) v) := by
  let G := cartesianStableFamily F (p F)
  let : Flat (q F) := G.prestable.flat
  have hNodal : ∀ (L : Type) [Field L] (t : Spec (CommRingCat.of L) ⟶ C F),
      AtWorstNodal (pullback.snd (q F) t) := by
    intro L _ t
    exact (G.prestable.geometricFibres L t).nodal
  exact actualNodalSectionProj_atWorstNodal (q F) (σ F) (pullback.diagonal_snd (p F)) hNodal K v

end WP.AlgebraicGeometry.MarkedCurves
