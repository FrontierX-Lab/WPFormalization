import Papers.WP.Proof.Geometry.Node.NodeRelativeNormalizationIso
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Under an actual étale change of the split-node chart, its
normalization is the Cartesian pullback of the original branch pair. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization
open scoped WP.Geometry.NodeNormalization

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem branchCartesian_normalization
    (K : Type) [Field K] {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of (CoordinateRing K))) :
    IsPullback (pullback.fst (branchMorphism K) g ≫ (relativeNormalizationIso K).hom)
      (pullback.snd (branchMorphism K) g) (totalQuotientMorphism K).fromNormalization g := by
  have H : IsPullback (relativeNormalizationIso K).hom (branchMorphism K)
      (totalQuotientMorphism K).fromNormalization (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [relativeNormalizationIso_hom_from, Category.comp_id]⟩
  simpa only [Category.comp_id] using (IsPullback.of_hasPullback (branchMorphism K) g).paste_horiz H

/-- The genuine normalization on the actual étale split-node chart is
the pullback of the two original polynomial branches. -/
def actualEtaleNodeNormalization_branchesIso
    (K : Type) [Field K] {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of (CoordinateRing K))) [Etale g] :
    (pullback.snd (totalQuotientMorphism K) g).normalization ≅ pullback (branchMorphism K) g :=
  asIso ((totalQuotientMorphism K).normalizationPullback g) ≪≫
    (branchCartesian_normalization K g).isoPullback.symm

/-- The chart normalization comparison respects the identical original
étale structure morphism. -/
theorem actualEtaleNodeNormalization_branchesIso_over
    (K : Type) [Field K] {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of (CoordinateRing K))) [Etale g] :
    (actualEtaleNodeNormalization_branchesIso K g).hom ≫ pullback.snd (branchMorphism K) g =
      (pullback.snd (totalQuotientMorphism K) g).fromNormalization := by
  let H := branchCartesian_normalization K g
  have hr : H.isoPullback.inv ≫ pullback.snd (branchMorphism K) g =
      pullback.snd (totalQuotientMorphism K).fromNormalization g := by
    calc
      _ = H.isoPullback.inv ≫ H.isoPullback.hom ≫
          pullback.snd (totalQuotientMorphism K).fromNormalization g :=
        congrArg (H.isoPullback.inv ≫ ·) H.isoPullback_hom_snd.symm
      _ = _ := Iso.inv_hom_id_assoc _ _
  change ((totalQuotientMorphism K).normalizationPullback g ≫ H.isoPullback.inv) ≫
    pullback.snd (branchMorphism K) g = _
  rw [Category.assoc, hr, Scheme.Hom.normalizationPullback_snd]

end WP.AlgebraicGeometry.MarkedCurves
