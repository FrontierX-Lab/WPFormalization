import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedRelativeDiagonal
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! The marked diagonal over an arbitrary scheme over the rationals,
given its affine finite-type representative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {S : Scheme.{0}} (F G : StableMarkedCurveFamily S g n)
  (p : S ⟶ Spec (CommRingCat.of ℚ)) (Y : Over S) [IsAffineHom Y.hom]
  (E : (actualStableMarkedIsomorphismZariskiSheaf F G).obj.RepresentableBy Y)

include p E in
/-- Formal unramifiedness and local quasi-finiteness of the actual
marked diagonal can be checked on the original base's affine cover. -/
theorem actualStableMarkedAffineDiagonal_overScheme [LocallyOfFiniteType Y.hom] :
    FormallyUnramified Y.hom ∧ LocallyQuasiFinite Y.hom := by
  let U := S.affineOpenCover
  have h (i : U.I₀) : FormallyUnramified (U.openCover.pullbackHom Y.hom i) ∧
      LocallyQuasiFinite (U.openCover.pullbackHom Y.hom i) := by
    let b := U.f i
    let hR : Algebra ℚ (U.X i) := (Spec.preimage (b ≫ p)).hom.toAlgebra
    let Z := (Over.pullback b).obj Y
    let : IsAffineHom Z.hom :=
      inferInstanceAs (IsAffineHom (pullback.snd Y.hom b))
    let : IsAffine Z.left := isAffine_of_isAffineHom Z.hom
    let : LocallyOfFiniteType Z.hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd Y.hom b))
    let a : yoneda.obj Z ≅
        (actualStableMarkedIsomorphismZariskiSheaf
          (cartesianStableFamily F b) (cartesianStableFamily G b)).obj :=
      (actualSchemeSliceYonedaRestriction b Y).symm ≪≫
        CategoryTheory.Functor.isoWhiskerLeft (Over.map b).op E.toIso ≪≫
          actualStableMarkedIsomorphismZariskiSheaf_cartesian F G b
    exact @actualStableMarkedAffineRepresentative_unramified_quasiFinite
      (U.X i) _ g n (cartesianStableFamily F b) (cartesianStableFamily G b) hR Z _ _
      (CategoryTheory.Functor.representableByEquiv.symm a)
  exact ⟨(IsZariskiLocalAtTarget.iff_of_openCover (P := @FormallyUnramified)
    U.openCover).mpr fun i => (h i).1,
    (IsZariskiLocalAtTarget.iff_of_openCover (P := @LocallyQuasiFinite)
      U.openCover).mpr fun i => (h i).2⟩

include p E in
/-- For a proper affine representative, the original families have a
finite formally unramified diagonal over the entire base. -/
theorem actualStableMarkedAffineDiagonal_of_proper [IsProper Y.hom] :
    IsFinite Y.hom ∧ FormallyUnramified Y.hom := by
  obtain ⟨hu, hq⟩ := actualStableMarkedAffineDiagonal_overScheme F G p Y E
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite Y.hom, hu⟩

end WP.AlgebraicGeometry.MarkedCurves
