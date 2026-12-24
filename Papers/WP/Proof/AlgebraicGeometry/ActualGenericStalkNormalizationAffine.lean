import Papers.WP.Proof.AlgebraicGeometry.ActualGenericStalkCoproductOpenRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedAffineEtaleNormalizationBaseChange

/-! The normalization in the original generic stalks restricts to the
absolute normalization on the actual affine opens of the original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

variable (X : Scheme.{0}) [IsReduced X] [IsNoetherian X]

private instance genericSource_finite : Finite ↥(∐ actualGenericStalkSpec X) := by
  let _ : Finite (genericPoints X) :=
    genericPoints.finite (finite_irreducibleComponents_of_isNoetherian (X := X))
  let _ (x : genericPoints X) : Subsingleton ↥(actualGenericStalkSpec X x) := by
    let _ : Field (X.presheaf.stalk x.val) :=
      (isField_stalk_of_closure_mem_irreducibleComponents X _ x.property).toField
    exact PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField _)
  exact (sigmaMk (actualGenericStalkSpec X)).finite_iff.mp inferInstance

instance : QuasiCompact (actualGenericStalkCoproductMap X) :=
  ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩

instance : QuasiSeparated (actualGenericStalkCoproductMap X) := by
  let _ : QuasiSeparatedSpace ↥(∐ actualGenericStalkSpec X) :=
    ⟨fun _ _ _ _ _ _ ↦ (Set.toFinite _).isCompact⟩
  infer_instance

private abbrev absNormMap (A : Type) [CommRing A] := actualAffineTotalQuotientMap A

private instance absNormMap_quasiCompact (A : Type) [CommRing A] :
    QuasiCompact (absNormMap A) := by
  let _ : IsAffineHom (absNormMap A) := inferInstanceAs (IsAffineHom (Spec.map _))
  infer_instance

private instance absNormMap_quasiSeparated (A : Type) [CommRing A] :
    QuasiSeparated (absNormMap A) := by
  let _ : IsAffineHom (absNormMap A) := inferInstanceAs (IsAffineHom (Spec.map _))
  infer_instance

variable {X} (A : Type) [CommRing A] [IsReduced A] [IsNoetherianRing A]
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]

private def affineGenericSourceIso :
    Spec (CommRingCat.of (FractionRing A)) ≅ pullback (actualGenericStalkCoproductMap X) i :=
  (actualAffineTotalQuotientGenericCoproductIso A).symm ≪≫
    (actualGenericStalkCoproductOpen_isPullback i).flip.isoPullback

omit [AlgebraicGeometry.IsNoetherian X] in
private theorem affineGenericSourceIso_over :
    (affineGenericSourceIso A i).hom ≫ pullback.snd (actualGenericStalkCoproductMap X) i =
      actualAffineTotalQuotientMap A := by
  change (actualAffineTotalQuotientGenericCoproductIso A).inv ≫
    (actualGenericStalkCoproductOpen_isPullback i).flip.isoPullback.hom ≫
      pullback.snd (actualGenericStalkCoproductMap X) i = _
  have h : (actualAffineTotalQuotientGenericCoproductIso A).hom ≫
      actualAffineTotalQuotientMap A = actualGenericStalkCoproductMap (Spec (CommRingCat.of A)) :=
    actualAffineTotalQuotientGenericCoproductIso_over A
  rw [IsPullback.isoPullback_hom_snd, ← h]
  exact Iso.inv_hom_id_assoc _ _

/-- The original normalization in the actual generic stalks pulls back
to the absolute normalization on the original affine open. -/
def actualGenericStalkNormalization_affinePullbackIso :
    (actualAffineTotalQuotientMap A).normalization ≅
      pullback (actualGenericStalkCoproductMap X).fromNormalization i :=
  actualRelativeNormalizationIso_of_sourceIso (actualAffineTotalQuotientMap A)
    (pullback.snd (actualGenericStalkCoproductMap X) i)
    (affineGenericSourceIso A i) (affineGenericSourceIso_over A i) ≪≫
      asIso ((actualGenericStalkCoproductMap X).normalizationPullback i)

/-- The normalization comparison is over the exact original affine
open with its actual normalized projection. -/
theorem actualGenericStalkNormalization_affinePullbackIso_over :
    (actualGenericStalkNormalization_affinePullbackIso A i).hom ≫
      pullback.snd (actualGenericStalkCoproductMap X).fromNormalization i =
        (actualAffineTotalQuotientMap A).fromNormalization := by
  simp only [actualGenericStalkNormalization_affinePullbackIso, Iso.trans_hom,
    Category.assoc, asIso_hom, Scheme.Hom.normalizationPullback_snd,
    actualRelativeNormalizationIso_of_sourceIso_over]

/-- The original absolute normalization map from the actual affine
open to the original global normalization. -/
abbrev actualGenericStalkNormalization_affineToGlobal :
    (actualAffineTotalQuotientMap A).normalization ⟶
      (actualGenericStalkCoproductMap X).normalization :=
  (actualGenericStalkNormalization_affinePullbackIso A i).hom ≫ pullback.fst _ _

/-- The exact actual affine normalized morphisms form a pullback. -/
theorem actualGenericStalkNormalization_affineIsPullback :
    IsPullback (actualGenericStalkNormalization_affineToGlobal A i)
      (actualAffineTotalQuotientMap A).fromNormalization
      (actualGenericStalkCoproductMap X).fromNormalization i := by
  let e := actualGenericStalkNormalization_affinePullbackIso A i
  refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl
    (actualGenericStalkNormalization_affinePullbackIso_over A i)
  rw [actualGenericStalkNormalization_affineToGlobal, Category.assoc, pullback.condition,
    ← Category.assoc, actualGenericStalkNormalization_affinePullbackIso_over]

private abbrev scalar (T : Type) [CommRing T] [Algebra A T] :=
  Spec.map (CommRingCat.ofHom (algebraMap A T))

variable (T : Type) [CommRing T] [Algebra A T] [Algebra.Etale A T]

private abbrev etaleNormalizationToAffine :
    (actualAffineTotalQuotientMap T).normalization ⟶
      (actualAffineTotalQuotientMap A).normalization :=
  (actualReducedAffineEtale_absNormalizationPullbackIso A T).hom ≫ pullback.fst _ _

omit [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsNoetherian X] in
private theorem etaleNormalizationIsPullback :
    IsPullback (etaleNormalizationToAffine A T) (actualAffineTotalQuotientMap T).fromNormalization
      (actualAffineTotalQuotientMap A).fromNormalization (scalar A T) := by
  let e := actualReducedAffineEtale_absNormalizationPullbackIso A T
  refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl
    (actualReducedAffineEtale_absNormalizationPullbackIso_over A T)
  rw [etaleNormalizationToAffine, Category.assoc, pullback.condition,
    ← Category.assoc, actualReducedAffineEtale_absNormalizationPullbackIso_over]

/-- The true absolute normalization on any actual affine étale chart
is the base change of the original global normalization. -/
theorem actualGenericStalkNormalization_affineEtaleIsPullback :
    IsPullback (etaleNormalizationToAffine A T ≫ actualGenericStalkNormalization_affineToGlobal A i)
      (actualAffineTotalQuotientMap T).fromNormalization
      (actualGenericStalkCoproductMap X).fromNormalization (scalar A T ≫ i) :=
  (etaleNormalizationIsPullback A T).paste_horiz
    (actualGenericStalkNormalization_affineIsPullback A i)

end WP.AlgebraicGeometry.MarkedCurves
