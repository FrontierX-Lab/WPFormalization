import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalCotangentUnchangedChart
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualProjCartierOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierIdeal

/-! The whole original marked family restricts unchanged over smooth choices of the new point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits KaehlerDifferential
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
  (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev W := pullback (p F) (p F)
private abbrev σ := pullback.diagonal (p F)
private abbrev q := pullback.snd (p F) (p F)
private abbrev V := StableUnpointedSmoothLocus F
private abbrev v := (stableUnpointedSmoothOpen F).ι
private abbrev pV := stableUnpointedSmoothProjection F
private abbrev Z := pullback (p F) (pV F)
private abbrev qV := pullback.snd (p F) (pV F)
private abbrev τ := stableUnpointedUniversalMark F
private abbrev c := stableUnpointedUniversalDiagonalProj_toProduct F

local instance smoothRestriction_origProper : IsProper (p F) := F.prestable.proper
local instance smoothRestriction_origNoetherian : IsLocallyNoetherian (C F) :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance smoothRestriction_origSeparated : (C F).IsSeparated := by
  constructor
  have h : IsSeparated (p F ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h
local instance smoothRestriction_prodNoetherian : IsLocallyNoetherian (W F) :=
  LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance smoothRestriction_prodSeparated : (W F).IsSeparated := by
  constructor
  have h : IsSeparated (q F ≫ terminal.from (C F)) := inferInstance
  rwa [terminal.comp_from] at h

/-- The original product restricted to a smooth choice of the new mark. -/
def actualUniversalProduct_smoothPointOpen : Z F ⟶ W F :=
  pullback.map (p F) (pV F) (p F) (p F) (𝟙 _) (v F) (𝟙 _)
    (by simp) (by simp [pV, stableUnpointedSmoothProjection])

instance actualUniversalProduct_smoothPointOpen_isOpenImmersion :
    IsOpenImmersion (actualUniversalProduct_smoothPointOpen F) := by
  unfold actualUniversalProduct_smoothPointOpen
  infer_instance

omit [IsLocallyNoetherian S] [S.IsSeparated] in
private theorem smoothPointOpen_snd :
    actualUniversalProduct_smoothPointOpen F ≫ q F = qV F ≫ v F := pullback.lift_snd _ _ _

omit [IsLocallyNoetherian S] [S.IsSeparated] in
private theorem smoothPointOpen_mark :
    τ F ≫ actualUniversalProduct_smoothPointOpen F = v F ≫ σ F := by
  apply pullback.hom_ext
  · rw [Category.assoc, show actualUniversalProduct_smoothPointOpen F ≫ pullback.fst (p F) (p F) =
        pullback.fst (p F) (pV F) ≫ 𝟙 _ from pullback.lift_fst _ _ _, Category.comp_id,
      stableUnpointedUniversalMark_intoCurve, Category.assoc, pullback.diagonal_fst, Category.comp_id]
  · rw [Category.assoc, smoothPointOpen_snd, ← Category.assoc, show τ F ≫ qV F = 𝟙 _ from pullback.lift_snd _ _ _,
      Category.id_comp, Category.assoc, pullback.diagonal_snd, Category.comp_id]

omit [IsLocallyNoetherian S] [S.IsSeparated] in
private theorem smoothPointOpen_mark_isPullback :
    IsPullback (τ F) (v F) (actualUniversalProduct_smoothPointOpen F) (σ F) :=
  BaseChange.sectionChart_isPullback (q F) (σ F) (pullback.diagonal_snd (p F))
    (qV F) (τ F) (pullback.lift_snd _ _ _) (v F) (actualUniversalProduct_smoothPointOpen F)
    (smoothPointOpen_snd F) (smoothPointOpen_mark F)

omit [IsLocallyNoetherian S] [S.IsSeparated] in
private theorem smoothPointOpen_ideal :
    (τ F).ker = (σ F).ker.comap (actualUniversalProduct_smoothPointOpen F) := by
  have H := smoothPointOpen_mark_isPullback F
  rw [← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

/-- The actual contraction is an isomorphism above every smooth choice of
the new marked point on the original curve. -/
theorem actualUniversalContraction_smoothPoint_isIso :
    IsIso (pullback.snd (c F) (actualUniversalProduct_smoothPointOpen F)) := by
  apply actualIdealDualProj_CartierOpen_isIso (σ F).ker (actualUniversalProduct_smoothPointOpen F)
  intro z
  rw [← smoothPointOpen_ideal F]
  exact actualStableMarkedIdeal_effectiveCartier (stableUnpointedUniversalSmoothMarkedFamily F) 0 z

/-- On the actual smooth-point base the whole universal cotangent is the
original relative diagonal conormal. -/
def actualUniversalCotangent_smoothPointIso :
    (Scheme.Modules.pullback (v F)).obj (stableUnpointedUniversalCanonicalCotangent F) ≅
      conormal (pullback.diagonal (pV F)) := by
  let : IsIso (pullback.snd (c F) (actualUniversalProduct_smoothPointOpen F)) :=
    actualUniversalContraction_smoothPoint_isIso F
  exact actualUniversalCotangent_unchangedChartIso F (v F) (actualUniversalProduct_smoothPointOpen F)
    (qV F) (τ F) (pullback.lift_snd _ _ _) (smoothPointOpen_snd F) (smoothPointOpen_mark F) ≪≫
      stableUnpointedUniversalSmoothCotangentIso F

/-- The cotangent of the whole actual universal family is the original
relative Kähler line on each compatible smooth affine chart. -/
def actualUniversalCotangent_smoothAffineIso (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (i : Spec (CommRingCat.of A) ⟶ V F) [IsOpenImmersion i]
    (u : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion u]
    (h : i ≫ pV F = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ u) :
    (Scheme.Modules.pullback (i ≫ v F)).obj (stableUnpointedUniversalCanonicalCotangent F) ≅
      tilde (ModuleCat.of A Ω[A⁄R]) := by
  let : IsSeparated (pV F) := inferInstanceAs (IsSeparated (v F ≫ p F))
  exact ((Scheme.Modules.pullbackComp i (v F)).app (stableUnpointedUniversalCanonicalCotangent F)).symm ≪≫
    (Scheme.Modules.pullback i).mapIso (actualUniversalCotangent_smoothPointIso F) ≪≫
      relativeDiagonalCotangent_affineRestrictionIso R A (pV F) i u h

end WP.AlgebraicGeometry.MarkedCurves
