import Papers.WP.Proof.Geometry.Node.NodeNormalizationGamma

/-! The existing Mathlib relative normalization of the total-quotient map is
identified with the actual branch spectrum, with its structure map preserved. -/
noncomputable section
namespace WP.Geometry.NodeNormalization
open Polynomial NodeAlgebra NodeBranchFinite AlgebraicGeometry CategoryTheory
open scoped WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization

variable (K : Type*) [Field K]

scoped instance totalQuotientMorphism_quasiCompact : QuasiCompact (totalQuotientMorphism K) := by
  dsimp only [totalQuotientMorphism]
  infer_instance

scoped instance totalQuotientMorphism_quasiSeparated :
    QuasiSeparated (totalQuotientMorphism K) := by
  dsimp only [totalQuotientMorphism]
  infer_instance

open scoped WP.Geometry.NodeNormalization

def normalizationTop : (Spec (CommRingCat.of (CoordinateRing K))).affineOpens :=
  ⟨⊤, isAffineOpen_top _⟩

def normalizationTopChart : Spec (CommRingCat.of (GammaClosure K)) ⟶
    (totalQuotientMorphism K).normalization :=
  (totalQuotientMorphism K).normalizationOpenCover.f (normalizationTop K)

scoped instance normalizationTopChart_openImmersion :
    IsOpenImmersion (normalizationTopChart K) :=
  (totalQuotientMorphism K).normalizationOpenCover.map_prop (normalizationTop K)

theorem normalizationTopChart_range : (normalizationTopChart K).opensRange = ⊤ :=
  ((totalQuotientMorphism K).fromNormalization_preimage (normalizationTop K)).symm

theorem normalizationTopChart_isIso : IsIso (normalizationTopChart K) :=
  isIso_of_isOpenImmersion_of_opensRange_eq_top _ (normalizationTopChart_range K)

def relativeNormalizationIso : Spec (CommRingCat.of (BranchProduct K)) ≅
    (totalQuotientMorphism K).normalization := by
  let := normalizationTopChart_isIso K
  exact Scheme.Spec.mapIso (gammaBranchEquiv K).toCommRingCatIso.op ≪≫
    asIso (normalizationTopChart K)

theorem relativeNormalizationIso_hom_from :
    (relativeNormalizationIso K).hom ≫ (totalQuotientMorphism K).fromNormalization =
      branchMorphism K := by
  change (Spec.map (CommRingCat.ofHom (gammaBranchEquiv K).toRingHom) ≫
    normalizationTopChart K) ≫ _ = _
  rw [Category.assoc]
  change Spec.map (CommRingCat.ofHom (gammaBranchEquiv K).toRingHom) ≫
    ((totalQuotientMorphism K).normalizationOpenCover.f (normalizationTop K) ≫
      (totalQuotientMorphism K).fromNormalization) = _
  have hi := (totalQuotientMorphism K).ι_fromNormalization (normalizationTop K)
  apply (congrArg (fun z => Spec.map (CommRingCat.ofHom
    (gammaBranchEquiv K).toRingHom) ≫ z) hi).trans
  change Spec.map (CommRingCat.ofHom (gammaBranchEquiv K).toRingHom) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap (GammaNode K) (GammaClosure K))) ≫
      (isAffineOpen_top (Spec (CommRingCat.of (CoordinateRing K)))).fromSpec) = _
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change gammaBranchEquiv K (algebraMap (GammaNode K) (GammaClosure K)
    ((gammaNodeEquiv K).symm a)) = branchInclusion K a
  rw [gammaBranchEquiv_base, RingEquiv.apply_symm_apply]

theorem fromNormalization_eq : (totalQuotientMorphism K).fromNormalization =
    (relativeNormalizationIso K).inv ≫ branchMorphism K := by
  rw [← relativeNormalizationIso_hom_from K, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

theorem relativeNormalization_from_finite :
    IsFinite (totalQuotientMorphism K).fromNormalization := by
  rw [fromNormalization_eq]
  let := branchMorphism_finite K
  infer_instance

theorem relativeNormalization_from_proper :
    IsProper (totalQuotientMorphism K).fromNormalization := by
  let := relativeNormalization_from_finite K
  infer_instance

def complexRelativeNormalizationIso : Spec (CommRingCat.of (BranchProduct ℂ)) ≅
    (totalQuotientMorphism ℂ).normalization := relativeNormalizationIso ℂ

end WP.Geometry.NodeNormalization
