import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedGenus
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionStructureSheafDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionEpi

/-! The actual contraction of every original geometric marked fibre is a quotient scheme map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev X := pullback (p F) (p F)
private abbrev σ := pullback.diagonal (p F)
private abbrev q := pullback.snd (p F) (p F)
private abbrev c := stableUnpointedUniversalDiagonalProj_toProduct F

local instance actualFieldContractionOriginalIsProper : IsProper (p F) := F.prestable.proper
local instance actualFieldContractionOriginalIsNoetherian : IsLocallyNoetherian (C F) := LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance actualFieldContractionProductIsNoetherian : IsLocallyNoetherian (X F) := LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance actualFieldContractionOriginalIsSeparated : (C F).IsSeparated := by
  constructor
  have h : IsSeparated (p F ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h
local instance actualFieldContractionProductIsSeparated : (X F).IsSeparated := by
  constructor
  have h : IsSeparated (q F ≫ terminal.from (C F)) := inferInstance
  rwa [terminal.comp_from] at h

variable {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ C F)

private abbrev φ := actualContractionBaseChange (c F) (q F) t

/-- The original marked fibre's actual contraction is topologically a quotient. -/
theorem stableUnpointedUniversalFieldContraction_isQuotientMap : IsQuotientMap (φ F t) := by
  let : IsProper (c F) := actualMarkedIdealDualRelativeProj_toBase_isProper (σ F)
  let : IsProper (φ F t) := MorphismProperty.of_isPullback (P := @IsProper)
    (actualContractionBaseChange_isPullback (c F) (q F) t) inferInstance
  let : Surjective (c F) := stableUnpointedUniversalMarkedContraction_surjective F
  let : Surjective (φ F t) := MorphismProperty.of_isPullback (P := @Surjective)
    (actualContractionBaseChange_isPullback (c F) (q F) t) inferInstance
  exact (φ F t).isClosedMap.isQuotientMap (φ F t).continuous (φ F t).surjective

/-- The same actual contraction identifies the full original structure sheaf
on every open of the original unmarked geometric fibre. -/
theorem stableUnpointedUniversalFieldContraction_app_isIso (U : (pullback (q F) t).Opens) :
    IsIso ((φ F t).app U) := by
  let G := cartesianStableFamily F (p F)
  let : Flat (q F) := G.prestable.flat
  let : Surjective (actualIdealDualRelativeProj_toBase (σ F).ker) :=
    stableUnpointedUniversalMarkedContraction_surjective F
  have hNodal : ∀ (L : Type) [Field L] (v : Spec (CommRingCat.of L) ⟶ C F),
      AtWorstNodal (pullback.snd (q F) v) := fun L _ v => (G.prestable.geometricFibres L v).nodal
  have H := actualNodalSectionProj_contraction_affineEtaleCover (q F) (σ F)
    (pullback.diagonal_snd (p F)) hNodal
  let : IsProper (c F) := actualMarkedIdealDualRelativeProj_toBase_isProper (σ F)
  let : IsProper (φ F t) := MorphismProperty.of_isPullback (P := @IsProper)
    (actualContractionBaseChange_isPullback (c F) (q F) t) inferInstance
  apply actualContraction_app_isIso_of_acyclicCover (φ F t) _ U
  intro x
  exact exists_actualContractionAcyclicAffineOpen_at (φ F t) (pullback.snd (q F) t)
    (actualContractionFibre_affineEtaleAcyclicCover t H) x

/-- The original marked contraction cancels morphisms of actual schemes. -/
theorem stableUnpointedUniversalFieldContraction_epi : Epi (φ F t) :=
  actualContraction_epi_of_surjective_sections (φ F t)
    (stableUnpointedUniversalFieldContraction_isQuotientMap F t).surjective
    (stableUnpointedUniversalFieldContraction_app_isIso F t)

end WP.AlgebraicGeometry.MarkedCurves
