import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedGeometricDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualSchemeSliceYonedaRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeFibreBijection
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Formal unramifiedness of affine finite-type presentations of
the actual marked diagonal over a rational ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Detect the relative differentials of a finite-type algebra on
the algebraic closures of the actual residue fields of the base. -/
theorem actualFormallyUnramified_of_geometricTensor [Algebra.FiniteType R A]
    (h : ∀ (K : Type) [Field K] [Algebra R K] [IsAlgClosed K],
      Algebra.FormallyUnramified K (K ⊗[R] A)) : Algebra.FormallyUnramified R A := by
  refine ⟨affineModule_subsingleton_of_relativeFibres (R := R) (A := A) ?_⟩
  intro z
  let k := z.asIdeal.ResidueField
  let K := AlgebraicClosure k
  let : Algebra.FormallyUnramified K (K ⊗[R] A) := h K
  let : Subsingleton (K ⊗[R] Ω[A⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquivBase R K A (K ⊗[R] A)).toEquiv.subsingleton
  apply (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right k K).mp
  exact (AlgebraTensorModule.cancelBaseChange R k K K Ω[A⁄R]).toEquiv.subsingleton

variable {g n : ℕ} (F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev rep (R A : Type) [CommRing R] [CommRing A] [Algebra R A] :=
  Over.mk (Spec.algebraMap R A)

private def affineBaseChange
    (E : (actualStableMarkedIsomorphismZariskiSheaf F G).obj.RepresentableBy (rep R A))
    (K : Type) [CommRing K] [Algebra R K] :
    (actualStableMarkedIsomorphismZariskiSheaf (cartesianStableFamily F (Spec.algebraMap R K))
      (cartesianStableFamily G (Spec.algebraMap R K))).obj.RepresentableBy (rep K (K ⊗[R] A)) := by
  let b := Spec.algebraMap R K
  let T := K ⊗[R] A
  have H : IsPullback (Spec.algebraMap A T) (Spec.algebraMap K T) (Spec.algebraMap R A) b :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R K A)).flip
  let i : rep K T ≅ (Over.pullback b).obj (rep R A) :=
    Over.isoMk H.isoPullback H.isoPullback_hom_snd
  exact CategoryTheory.Functor.representableByEquiv.symm (yoneda.mapIso i ≪≫
    (actualSchemeSliceYonedaRestriction b (rep R A)).symm ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (Over.map b).op E.toIso ≪≫
    actualStableMarkedIsomorphismZariskiSheaf_cartesian F G b)

/-- Over any rational algebra, an affine finite-type representative
of the actual marked isomorphisms is formally unramified. -/
theorem actualStableMarkedRelativeDiagonal_formallyUnramified [Algebra ℚ R]
    [Algebra.FiniteType R A]
    (E : (actualStableMarkedIsomorphismZariskiSheaf F G).obj.RepresentableBy (rep R A)) :
    FormallyUnramified (Spec.algebraMap R A) := by
  apply (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mpr
  apply RingHom.formallyUnramified_algebraMap.mpr
  apply actualFormallyUnramified_of_geometricTensor
  intro K _ _ _
  let : CharZero K :=
    charZero_of_injective_ringHom ((algebraMap R K).comp (algebraMap ℚ R)).injective
  let e := affineBaseChange F G E K
  have he := (actualStableMarkedGeometricDiagonal_finite_etale _ _ e).2
  let : Algebra.Etale K (K ⊗[R] A) := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he)
  infer_instance

/-- Both properties are intrinsic to the affine representative over
the original base, without a specified presentation of its algebra. -/
theorem actualStableMarkedAffineRepresentative_unramified_quasiFinite [Algebra ℚ R]
    (Y : Over (Spec (CommRingCat.of R))) [IsAffine Y.left] [LocallyOfFiniteType Y.hom]
    (E : (actualStableMarkedIsomorphismZariskiSheaf F G).obj.RepresentableBy Y) :
    FormallyUnramified Y.hom ∧ LocallyQuasiFinite Y.hom := by
  let B := Γ(Y.left, ⊤)
  let e := Y.left.isoSpec
  let : Algebra R B := (Spec.preimage (e.inv ≫ Y.hom)).hom.toAlgebra
  have he : e.inv ≫ Y.hom = Spec.algebraMap R B := (Spec.map_preimage _).symm
  let i : rep R B ≅ Y := Over.isoMk e.symm he
  have ht : LocallyOfFiniteType (Spec.algebraMap R B) := by
    rw [← he]
    infer_instance
  let : Algebra.FiniteType R B := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ht)
  have hu := actualStableMarkedRelativeDiagonal_formallyUnramified F G (E.ofIsoObj i)
  let : Algebra.FormallyUnramified R B := RingHom.formallyUnramified_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mp hu)
  have hq : LocallyQuasiFinite (Spec.algebraMap R B) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mpr
      (RingHom.quasiFinite_algebraMap.mpr inferInstance)
  rw [← he] at hu hq
  exact ⟨(MorphismProperty.cancel_left_of_respectsIso (P := @FormallyUnramified)
    e.inv Y.hom).mp hu, (MorphismProperty.cancel_left_of_respectsIso
      (P := @LocallyQuasiFinite) e.inv Y.hom).mp hq⟩

end WP.AlgebraicGeometry.MarkedCurves
