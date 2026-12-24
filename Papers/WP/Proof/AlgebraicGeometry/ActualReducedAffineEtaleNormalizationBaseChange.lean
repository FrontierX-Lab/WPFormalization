import Papers.WP.Proof.AlgebraicGeometry.ActualReducedNoetherianTotalQuotient
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationSourceIso
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The genuine absolute normalization of any reduced Noetherian affine
ring commutes with actual étale affine scalar change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

variable (A T : Type) [CommRing A] [IsNoetherianRing A] [IsReduced A]
  [CommRing T] [Algebra A T] [Algebra.Etale A T]

omit [IsNoetherianRing A] [IsReduced A] [Algebra.Etale A T] in
private theorem tensorTotalQuotient_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        FractionRing A →ₐ[A] T ⊗[A] FractionRing A).toRingHom))
      (scalar T (T ⊗[A] FractionRing A)) (scalar A (FractionRing A)) (scalar A T) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct A T (FractionRing A))).flip

private def totalQuotientPullbackIso :
    Spec (CommRingCat.of (FractionRing T)) ≅ pullback (scalar A (FractionRing A)) (scalar A T) := by
  let Q := FractionRing A
  let _ : IsFractionRing T (T ⊗[A] Q) :=
    actualEtaleReducedNoetherian_totalQuotient_isFractionRing A T
  let e := IsLocalization.algEquiv T⁰ (T ⊗[A] Q) (FractionRing T)
  exact Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫
    (tensorTotalQuotient_isPullback A T).isoPullback

set_option maxHeartbeats 750000 in
-- The true total quotient comparison fixes the actual chart's original coefficients.
private theorem totalQuotientPullbackIso_over :
    (totalQuotientPullbackIso A T).hom ≫ pullback.snd (scalar A (FractionRing A)) (scalar A T) =
      scalar T (FractionRing T) := by
  let Q := FractionRing A
  let _ : IsFractionRing T (T ⊗[A] Q) :=
    actualEtaleReducedNoetherian_totalQuotient_isFractionRing A T
  let e := IsLocalization.algEquiv T⁰ (T ⊗[A] Q) (FractionRing T)
  let H := tensorTotalQuotient_isPullback A T
  change (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ H.isoPullback.hom) ≫
    pullback.snd (scalar A Q) (scalar A T) = _
  rw [Category.assoc, H.isoPullback_hom_snd, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext e.commutes

/-- The absolute normalization of a genuine affine étale chart over an
original reduced Noetherian base is the pullback of the actual absolute
normalization of that original affine base. -/
def actualReducedAffineEtale_absNormalizationPullbackIso :
    (scalar T (FractionRing T)).normalization ≅
      pullback (scalar A (FractionRing A)).fromNormalization (scalar A T) := by
  let f := scalar A (FractionRing A)
  let g := scalar A T
  let _ : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  exact actualRelativeNormalizationIso_of_sourceIso (scalar T (FractionRing T)) (pullback.snd f g)
    (totalQuotientPullbackIso A T) (totalQuotientPullbackIso_over A T) ≪≫
      asIso (f.normalizationPullback g)

/-- The affine étale comparison keeps the structure morphism from the
same literal normalized chart to the same actual affine chart. -/
theorem actualReducedAffineEtale_absNormalizationPullbackIso_over :
    (actualReducedAffineEtale_absNormalizationPullbackIso A T).hom ≫
      pullback.snd (scalar A (FractionRing A)).fromNormalization (scalar A T) =
        (scalar T (FractionRing T)).fromNormalization := by
  simp only [actualReducedAffineEtale_absNormalizationPullbackIso, Iso.trans_hom,
    Category.assoc, asIso_hom, Scheme.Hom.normalizationPullback_snd,
    actualRelativeNormalizationIso_of_sourceIso_over]

end WP.AlgebraicGeometry.MarkedCurves
