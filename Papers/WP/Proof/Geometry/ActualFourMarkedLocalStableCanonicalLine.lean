import Papers.WP.Proof.AlgebraicGeometry.GlobalFourMarkedStableFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicArbitraryBase
import Papers.WP.Proof.Geometry.ActualMarkedConormalTransitions

/-! The genuine stable-family canonical logarithmic line is anchored in
each original conic by its own Cartesian base change and original markings. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.GlobalFourMarked WP.Geometry.GlobalStability WP.Geometry.ThreePatchBase
open WP.Geometry.SmoothParameterChanges WP.Geometry.OriginalMarkedCartier

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private theorem canonicalLocal_isPullback (i : Fin 3) : IsPullback
    (ProjectiveMarkedSmoothing.structureMorphism K ≫ (markedBaseIso K).hom)
    (localInclusion K i) (localBase K i) (projection K) := by
  apply (local_isPullback K i).of_iso (Iso.refl _) (markedBaseIso K) (Iso.refl _) (Iso.refl _)
  · rw [Iso.refl_hom, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [localBase, Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- The actual affine restriction of the global stable family is the
original marked conic over its original affine parameter. -/
def actualFourMarkedCanonicalLocalIso (i : Fin 3) :
    ProjectiveMarkedSmoothing.Family K ≅ Changed K (localBase K i) :=
  (canonicalLocal_isPullback K i).flip.isoPullback

@[reassoc] theorem actualFourMarkedCanonicalLocalIso_total (i : Fin 3) :
    (actualFourMarkedCanonicalLocalIso K i).hom ≫ pullback.fst (projection K) (localBase K i) =
      localInclusion K i := (canonicalLocal_isPullback K i).flip.isoPullback_hom_fst

@[reassoc] theorem actualFourMarkedCanonicalLocalIso_ground (i : Fin 3) :
    (actualFourMarkedCanonicalLocalIso K i).hom ≫ changedProjection K (localBase K i) =
      ProjectiveMarkedSmoothing.structureMorphism K ≫ (markedBaseIso K).hom :=
  (canonicalLocal_isPullback K i).flip.isoPullback_hom_snd

/-- The affine restriction uses each original ordered section via its
original label permutation on the corresponding parameter chart. -/
@[reassoc] theorem actualFourMarkedCanonicalLocalIso_mark (i : Fin 3) (j : Fin 4) :
    (markedBaseIso K).inv ≫ ProjectiveMarkedSmoothing.mark K (labelPermutation i j) ≫
      (actualFourMarkedCanonicalLocalIso K i).hom = changedMark K (localBase K i) j := by
  apply pullback.hom_ext
  · rw [changedMark_total, Category.assoc, Category.assoc,
      actualFourMarkedCanonicalLocalIso_total, ← sectionMap_original, localBase, Category.assoc]
  · change _ ≫ changedProjection K (localBase K i) = _
    rw [Category.assoc, Category.assoc, actualFourMarkedCanonicalLocalIso_ground,
      ← Category.assoc (ProjectiveMarkedSmoothing.mark K (labelPermutation i j)),
      ProjectiveMarkedSmoothing.mark_snd, Category.id_comp, Iso.inv_hom_id]
    change 𝟙 _ = changedMark K (localBase K i) j ≫ changedProjection K (localBase K i)
    exact (changedMark_ground K (localBase K i) j).symm

/-- The original stable canonical logarithmic line on this original conic,
using the actual canonical module and the actual marking divisor. -/
def actualFourMarkedOriginalStableCanonicalLogLine (i : Fin 3) :
    (ProjectiveMarkedSmoothing.Family K).Modules :=
  (Scheme.Modules.pullback (actualFourMarkedCanonicalLocalIso K i).hom).obj
    (actualStableCanonicalLogarithmicLine_arbitraryBase
      (changedFourMarkedStableFamily K (localBase K i)))

end WP.Geometry.GlobalConormal
