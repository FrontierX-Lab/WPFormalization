import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentCharts
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjContraction
import Papers.WP.Proof.AlgebraicGeometry.AffineSectionCotangentDifferentials
import Papers.WP.Proof.Geometry.Node.OriginalConicExtResidueTransitions

/-! The actual cotangent line of the new point on the expanded affine node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

private abbrev markedLaurentPoint : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of (LaurentPolynomial B)) :=
  Spec.map (CommRingCat.ofHom (laurentMark B).toRingHom)

/-- The actual conormal of the new mark is its affine augmentation conormal in the
genuine open Laurent chart. -/
def expandedMark_conormalIso :
    conormal (expandedMark u v) ≅
      tilde (ModuleCat.of B (RingHom.ker (laurentMark B).toRingHom).Cotangent) := by
  let p := expandedProjection u v
  let σ := expandedMark u v
  let t := markedLaurentPoint (B := B)
  let j := expandedMarkChart u v
  let : IsProper (contraction u v) := contraction_isProper_of_incidenceProj u v
  let : IsSeparated p := inferInstanceAs (IsSeparated (contraction u v ≫
    Spec.map (CommRingCat.ofHom (algebraMap B (OriginalRing u v)))))
  have hs : σ ≫ p = 𝟙 _ := expandedMark_section u v
  let : IsClosedImmersion (σ ≫ p) := hs.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
  let : IsClosedImmersion σ := IsClosedImmersion.of_comp σ p
  let : IsClosedImmersion t := IsClosedImmersion.spec_of_surjective _ fun b =>
    ⟨algebraMap B (LaurentPolynomial B) b, (laurentMark B).commutes b⟩
  have ht : t ≫ (j ≫ p) = 𝟙 _ := by
    rw [← Category.assoc]
    exact hs
  have hsq : t ≫ j = 𝟙 _ ≫ σ := (Category.id_comp _).symm
  have hp : IsPullback t (𝟙 _) j σ :=
    BaseChange.sectionChart_isPullback p σ hs (j ≫ p) t ht (𝟙 _) j (Category.comp_id _).symm hsq
  let f := conormalMap σ t j (𝟙 _) hsq
  let : IsIso f := BaseChange.openConormalMap_isIso _ _ _ _ hsq hp
  exact ((Scheme.Modules.pullbackId _).app (conormal σ)).symm ≪≫ asIso f ≪≫
    affineSectionConormalAssociatedIso (laurentMark B)

/-- The original Laurent section evaluates its genuine cotangent differential in the
unchanged coefficient-ring line. -/
def expandedMark_affineCotangentLine :
    (RingHom.ker (laurentMark B).toRingHom).Cotangent ≃ₗ[B] B := by
  let A := LaurentPolynomial B
  let : Algebra A B := (laurentMark B).toRingHom.toAlgebra
  let : IsScalarTower B A B := IsScalarTower.of_algebraMap_eq fun b =>
    ((laurentMark B).commutes b).symm
  let : IsScalarTower B (Polynomial B) A :=
    IsScalarTower.of_algebraMap_eq fun c => (Polynomial.toLaurent_C c).symm
  let : Algebra.FormallySmooth (Polynomial B) A :=
    Algebra.FormallySmooth.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial B))
  let : Algebra.FormallySmooth B A :=
    Algebra.FormallySmooth.comp B (Polynomial B) A
  exact (affineSectionCotangentDifferentials (laurentMark B)) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (WP.Geometry.ConicNativeExt.laurentDifferentialCoordinate B) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid A B B

/-- The true cotangent sheaf of the new point on the original node expansion is a line. -/
def expandedMark_conormalLine : conormal (expandedMark u v) ≅ unit (Spec (CommRingCat.of B)) :=
  expandedMark_conormalIso u v ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso (expandedMark_affineCotangentLine (B := B)).toModuleIso ≪≫ tildeSelf

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
