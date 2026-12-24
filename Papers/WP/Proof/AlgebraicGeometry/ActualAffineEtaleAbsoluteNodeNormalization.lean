import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeNormalizedBranches
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatQuasiFiniteTotalQuotient
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationSourceIso

/-! The absolute scheme normalization of the actual affine étale node
chart, in its own total quotient ring, is its actual branch product
pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization
open scoped TensorProduct nonZeroDivisors WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev affineScalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

variable (K T : Type) [Field K] [CommRing T] [Algebra (CoordinateRing K) T]

private theorem nodeTensor_isPullback (B : Type) [CommRing B] [Algebra (CoordinateRing K) B] :
    IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      B →ₐ[CoordinateRing K] T ⊗[CoordinateRing K] B).toRingHom))
      (affineScalar T (T ⊗[CoordinateRing K] B))
      (affineScalar (CoordinateRing K) B) (affineScalar (CoordinateRing K) T) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct (CoordinateRing K) T B)).flip

variable [Algebra.Etale (CoordinateRing K) T]

private def absoluteNodeGenericPullbackIso :
    Spec (CommRingCat.of (FractionRing T)) ≅
      pullback (totalQuotientMorphism K) (affineScalar (CoordinateRing K) T) := by
  let A := CoordinateRing K
  let Q := FractionRing A
  let _ : IsFractionRing T (T ⊗[A] Q) := actualEtaleSplitNode_totalQuotient_isFractionRing K T
  let e := IsLocalization.algEquiv T⁰ (T ⊗[A] Q) (FractionRing T)
  exact Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫
    (nodeTensor_isPullback K T Q).isoPullback

set_option maxHeartbeats 900000 in
-- The localization isomorphism preserves the original affine chart coefficients.
private theorem absoluteNodeGenericPullbackIso_over :
    (absoluteNodeGenericPullbackIso K T).hom ≫
        pullback.snd (totalQuotientMorphism K) (affineScalar (CoordinateRing K) T) =
      affineScalar T (FractionRing T) := by
  let A := CoordinateRing K
  let Q := FractionRing A
  let _ : IsFractionRing T (T ⊗[A] Q) := actualEtaleSplitNode_totalQuotient_isFractionRing K T
  let e := IsLocalization.algEquiv T⁰ (T ⊗[A] Q) (FractionRing T)
  let H := nodeTensor_isPullback K T Q
  change (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ H.isoPullback.hom) ≫
    pullback.snd (affineScalar A Q) (affineScalar A T) = _
  rw [Category.assoc, H.isoPullback_hom_snd, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext e.commutes

set_option maxHeartbeats 1300000 in
-- First identify the literal total quotient source, then the true relative normalization.
/-- The absolute normalization of the actual affine étale node chart
is the spectrum of the actual ring obtained by pulling back both
original normalized polynomial branches. -/
def actualAffineEtaleNode_absNormalizationIso :
    (affineScalar T (FractionRing T)).normalization ≅
      Spec (CommRingCat.of (T ⊗[CoordinateRing K] BranchProduct K)) := by
  let A := CoordinateRing K
  let g := affineScalar A T
  let f := totalQuotientMorphism K
  let _ : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  exact actualRelativeNormalizationIso_of_sourceIso (affineScalar T (FractionRing T))
    (pullback.snd f g) (absoluteNodeGenericPullbackIso K T)
    (absoluteNodeGenericPullbackIso_over K T) ≪≫
      actualEtaleNodeNormalization_branchesIso K g ≪≫
      (nodeTensor_isPullback K T (BranchProduct K)).isoPullback.symm

set_option maxHeartbeats 1300000 in
-- The composite normalization comparison has exactly the original projection.
/-- The exact structure morphism of the original affine chart is
preserved in its actual absolute normalization comparison. -/
theorem actualAffineEtaleNode_absNormalizationIso_over :
    (actualAffineEtaleNode_absNormalizationIso K T).hom ≫
      affineScalar T (T ⊗[CoordinateRing K] BranchProduct K) =
      (affineScalar T (FractionRing T)).fromNormalization := by
  let A := CoordinateRing K
  let g := affineScalar A T
  let f := totalQuotientMorphism K
  let _ : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  let H := nodeTensor_isPullback K T (BranchProduct K)
  have hH : H.isoPullback.inv ≫ affineScalar T (T ⊗[A] BranchProduct K) =
      pullback.snd (branchMorphism K) g := by
    calc
      _ = H.isoPullback.inv ≫ H.isoPullback.hom ≫ pullback.snd (branchMorphism K) g :=
        congrArg (H.isoPullback.inv ≫ ·) H.isoPullback_hom_snd.symm
      _ = _ := Iso.inv_hom_id_assoc _ _
  simp only [actualAffineEtaleNode_absNormalizationIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  change (actualRelativeNormalizationIso_of_sourceIso (affineScalar T (FractionRing T))
      (pullback.snd f g) (absoluteNodeGenericPullbackIso K T)
      (absoluteNodeGenericPullbackIso_over K T)).hom ≫
    (actualEtaleNodeNormalization_branchesIso K g).hom ≫ H.isoPullback.inv ≫ _ = _
  rw [hH, actualEtaleNodeNormalization_branchesIso_over,
    actualRelativeNormalizationIso_of_sourceIso_over]

end WP.AlgebraicGeometry.MarkedCurves
