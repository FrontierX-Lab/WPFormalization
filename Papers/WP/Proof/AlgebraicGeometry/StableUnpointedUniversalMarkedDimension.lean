import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveDimension
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedNodal
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedConnected

/-! The literal universal marked curve has actual pure curve dimension on each field fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev q := pullback.snd (p F) (p F)
private abbrev c := stableUnpointedUniversalDiagonalProj_toProduct F

local instance actualUniversalDimensionProper : IsProper (p F) := F.prestable.proper
local instance actualUniversalDimensionBaseNoeth : IsLocallyNoetherian (C F) :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance actualUniversalDimensionProductNoeth : IsLocallyNoetherian (pullback (p F) (p F)) :=
  LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance actualUniversalDimensionProductSeparated : (pullback (p F) (p F)).IsSeparated := by
  constructor
  have h : IsSeparated ((q F ≫ p F) ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h

/-- Every actual field fibre of the original marked universal expansion is
one-dimensional. The lower bound uses the literal proper surjective
contraction to its unchanged original field curve. -/
theorem stableUnpointedUniversalMarkedProjection_dimension
    (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ C F) :
    topologicalKrullDim ↥(pullback (stableUnpointedUniversalDiagonalProj_toNewPoint F) v) = 1 := by
  apply le_antisymm
  · exact actualNodalCurve_dimensionLeOne _ (stableUnpointedUniversalMarkedProjection_atWorstNodal F K v)
  · let G := cartesianStableFamily F (p F)
    let h := (IsPullback.of_hasPullback (q F) v).flip
    let h' := (IsPullback.of_hasPullback (c F ≫ q F) v).flip
    let j := h.lift (pullback.snd (c F ≫ q F) v) (pullback.fst (c F ≫ q F) v ≫ c F)
      (by rw [h'.w, Category.assoc])
    have hCart : IsPullback (pullback.fst (c F ≫ q F) v) j (c F) (pullback.fst (q F) v) :=
      (h'.of_right' h).flip
    let : IsProper (c F) := actualMarkedIdealDualRelativeProj_toBase_isProper (pullback.diagonal (p F))
    let : Surjective (c F) := stableUnpointedUniversalMarkedContraction_surjective F
    let : IsProper j := MorphismProperty.of_isPullback (P := @IsProper) hCart inferInstance
    let : Surjective j := MorphismProperty.of_isPullback (P := @Surjective) hCart inferInstance
    have hBase : topologicalKrullDim ↥(pullback (q F) v) = 1 :=
      (G.prestable.geometricFibres K v).dimension
    exact actualScheme_oneLeDimension_of_specializingSurj j j.surjective j.isClosedMap.specializingMap
      hBase.symm.le

end WP.AlgebraicGeometry.MarkedCurves
