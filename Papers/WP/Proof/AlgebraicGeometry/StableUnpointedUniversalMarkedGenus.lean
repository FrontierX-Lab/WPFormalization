import Papers.WP.Proof.AlgebraicGeometry.ActualContractionNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalContractionFibreCharts
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedDimension
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedConstants

/-! The actual marked universal curve preserves arithmetic genus on every field fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev X := pullback (p F) (p F)
private abbrev σ := pullback.diagonal (p F)
private abbrev q := pullback.snd (p F) (p F)
private abbrev c := stableUnpointedUniversalDiagonalProj_toProduct F
private abbrev Q := stableUnpointedUniversalDiagonalProj_toNewPoint F

local instance actualUniversalGenusOldProper : IsProper (p F) := F.prestable.proper
local instance actualUniversalGenusBaseNoeth : IsLocallyNoetherian (C F) :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance actualUniversalGenusProductNoeth : IsLocallyNoetherian (X F) :=
  LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance actualUniversalGenusBaseSeparated : (C F).IsSeparated := by
  constructor
  have h : IsSeparated (p F ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h
local instance actualUniversalGenusProductSeparated : (X F).IsSeparated := by
  constructor
  have h : IsSeparated (q F ≫ terminal.from (C F)) := inferInstance
  rwa [terminal.comp_from] at h

/-- The literal marked universal contraction preserves native structural
H¹ on every field fibre with its original coefficient action. -/
opaque stableUnpointedUniversalMarkedProjection_H1Equiv
    (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ C F) :
    nativeStructureCohomology (pullback.snd (q F) t) 1 ≃ₗ[K]
      nativeStructureCohomology (pullback.snd (Q F) t) 1 := by
  let G := cartesianStableFamily F (p F)
  let : Flat (q F) := G.prestable.flat
  let : Surjective (actualIdealDualRelativeProj_toBase (σ F).ker) :=
    stableUnpointedUniversalMarkedContraction_surjective F
  have hNodal : ∀ (L : Type) [Field L] (v : Spec (CommRingCat.of L) ⟶ C F),
      AtWorstNodal (pullback.snd (q F) v) := fun L _ v => (G.prestable.geometricFibres L v).nodal
  have H := actualNodalSectionProj_contraction_affineEtaleCover (q F) (σ F)
    (pullback.diagonal_snd (p F)) hNodal
  let j := actualContractionBaseChange (c F) (q F) t
  let : IsProper (c F) := actualMarkedIdealDualRelativeProj_toBase_isProper (σ F)
  let : IsProper j := MorphismProperty.of_isPullback (P := @IsProper)
    (actualContractionBaseChange_isPullback (c F) (q F) t) inferInstance
  let e := actualContractionNativeH1Equiv j (pullback.snd (q F) t)
    (actualContractionFibre_affineEtaleAcyclicCover t H)
  change nativeAffineStructureCohomology (pullback.snd (q F) t) 1 ≃ₗ[K]
    nativeAffineStructureCohomology (pullback.snd (Q F) t) 1
  have he : j ≫ pullback.snd (q F) t = pullback.snd (Q F) t := actualContractionBaseChange_snd (c F) (q F) t
  exact Eq.mp (congrArg (fun q' : pullback (Q F) t ⟶ Spec (CommRingCat.of K) =>
    nativeAffineStructureCohomology (pullback.snd (q F) t) 1 ≃ₗ[K] nativeAffineStructureCohomology q' 1) he) e

/-- The literal marked universal field fibre has finite native H¹. -/
theorem stableUnpointedUniversalMarkedProjection_finiteH1
    (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ C F) :
    Module.Finite K (nativeStructureCohomology (pullback.snd (Q F) t) 1) := by
  let G := cartesianStableFamily F (p F)
  let : Module.Finite K (nativeStructureCohomology (pullback.snd (q F) t) 1) :=
    (G.prestable.geometricFibres K t).finiteH1
  let e := stableUnpointedUniversalMarkedProjection_H1Equiv F K t
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

/-- All geometric field fibres of the literal universal marked projection
are prestable of the original arithmetic genus. -/
theorem stableUnpointedUniversalMarkedFieldFibre
    (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ C F) :
    PrestableFieldFibre (pullback.snd (Q F) t) g where
  proper := by
    let : IsProper (Q F) := stableUnpointedUniversalDiagonalProj_toNewPoint_isProper F
    infer_instance
  dimension := stableUnpointedUniversalMarkedProjection_dimension F K t
  constants := stableUnpointedUniversalMarkedProjection_constants F K t
  finiteH1 := stableUnpointedUniversalMarkedProjection_finiteH1 F K t
  genus := by
    let G := cartesianStableFamily F (p F)
    let e := stableUnpointedUniversalMarkedProjection_H1Equiv F K t
    exact e.finrank_eq.symm.trans ((G.prestable.geometricFibres K t).genus)
  nodal := stableUnpointedUniversalMarkedProjection_atWorstNodal F K t

end WP.AlgebraicGeometry.MarkedCurves
