import Papers.WP.Proof.Geometry.Node.GeneralFieldFibreScalars
import Papers.WP.Proof.Geometry.Node.ProjectiveSectionChartPreimages

/-! Actual infinity-chart pullbacks of the original K-family at arbitrary rho.
Their polynomial coefficient map is rho, with unchanged B[z] scalar action. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralFieldFibre
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing
universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

abbrev InfinityChart (b : Bool) := pullback (toTotal K L ρ)
  (ProjectiveZeroFiber.familyInfinityEmbedding K b)
def infinityToFibre (b : Bool) : InfinityChart K L ρ b ⟶ Fibre K L ρ := pullback.fst _ _
def infinityToPolynomial (b : Bool) : InfinityChart K L ρ b ⟶
    Spec (CommRingCat.of (Polynomial (Polynomial K))) := pullback.snd _ _

scoped instance infinityToFibre_open (b : Bool) : IsOpenImmersion (infinityToFibre K L ρ b) := by
  dsimp only [infinityToFibre]
  infer_instance
open scoped WP.Geometry.GeneralFieldFibre

@[reassoc] theorem infinityChart_square (b : Bool) : infinityToFibre K L ρ b ≫ toTotal K L ρ =
    infinityToPolynomial K L ρ b ≫ ProjectiveZeroFiber.familyInfinityEmbedding K b := pullback.condition

theorem infinityChart_isPullback (b : Bool) : IsPullback (infinityToPolynomial K L ρ b)
    (infinityToFibre K L ρ b ≫ structureMorphism K L ρ)
      (ProjectiveInfinityZero.polynomialBase K) (fieldPoint K L ρ) := by
  have h := (IsPullback.of_hasPullback (toTotal K L ρ)
    (ProjectiveZeroFiber.familyInfinityEmbedding K b)).flip.paste_vert
      (IsPullback.of_hasPullback (ProjectiveSmoothing.structureMorphism K) (fieldPoint K L ρ))
  change IsPullback (infinityToPolynomial K L ρ b)
    (infinityToFibre K L ρ b ≫ structureMorphism K L ρ)
      (ProjectiveZeroFiber.familyInfinityEmbedding K b ≫ ProjectiveSmoothing.structureMorphism K)
        (fieldPoint K L ρ) at h
  rw [ProjectiveZeroFiber.familyInfinityEmbedding_base] at h
  exact h

abbrev PolynomialFibre := pullback (ProjectiveInfinityZero.polynomialBase K) (fieldPoint K L ρ)
def infinityPolynomialFibreIso (b : Bool) : InfinityChart K L ρ b ≅ PolynomialFibre K L ρ :=
  (infinityChart_isPullback K L ρ b).isoPullback

def coefficientEvaluation : Polynomial (Polynomial K) →+* Polynomial L := Polynomial.mapRingHom ρ

def polynomialFibreIso : PolynomialFibre K L ρ ≅ Spec (CommRingCat.of (Polynomial L)) := by
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  exact NonzeroProjectiveLine.genericPolynomialFibreIso (Polynomial K) L

@[reassoc] theorem polynomialFibreIso_inv_fst : (polynomialFibreIso K L ρ).inv ≫
    pullback.fst (ProjectiveInfinityZero.polynomialBase K) (fieldPoint K L ρ) =
      Spec.map (CommRingCat.ofHom (coefficientEvaluation K L ρ)) := by
  let : Algebra (Polynomial K) L := pointAlgebra K L ρ
  let : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  let : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  exact NonzeroProjectiveLine.genericPolynomialFibreIso_inv_fst (Polynomial K) L

@[reassoc] theorem polynomialFibreIso_inv_snd : (polynomialFibreIso K L ρ).inv ≫
    pullback.snd (ProjectiveInfinityZero.polynomialBase K) (fieldPoint K L ρ) =
      Spec.map (CommRingCat.ofHom (algebraMap L (Polynomial L))) := by
  let : Algebra (Polynomial K) L := pointAlgebra K L ρ
  let : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  let : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  exact NonzeroProjectiveLine.genericPolynomialFibreIso_inv_snd (Polynomial K) L

def infinityAffineIso (b : Bool) : InfinityChart K L ρ b ≅ Spec (CommRingCat.of (Polynomial L)) :=
  infinityPolynomialFibreIso K L ρ b ≪≫ polynomialFibreIso K L ρ

@[reassoc] theorem infinityAffineIso_inv_polynomial (b : Bool) : (infinityAffineIso K L ρ b).inv ≫
    infinityToPolynomial K L ρ b = Spec.map (CommRingCat.ofHom (coefficientEvaluation K L ρ)) := by
  have h := (infinityChart_isPullback K L ρ b).isoPullback_hom_fst
  change (infinityPolynomialFibreIso K L ρ b).hom ≫
    pullback.fst (ProjectiveInfinityZero.polynomialBase K) (fieldPoint K L ρ) = _ at h
  rw [infinityAffineIso, Iso.trans_inv, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  exact polynomialFibreIso_inv_fst K L ρ

@[reassoc] theorem infinityAffineIso_inv_ground (b : Bool) : (infinityAffineIso K L ρ b).inv ≫
    infinityToFibre K L ρ b ≫ structureMorphism K L ρ =
      Spec.map (CommRingCat.ofHom (algebraMap L (Polynomial L))) := by
  have h := (infinityChart_isPullback K L ρ b).isoPullback_hom_snd
  change (infinityPolynomialFibreIso K L ρ b).hom ≫
    pullback.snd (ProjectiveInfinityZero.polynomialBase K) (fieldPoint K L ρ) = _ at h
  rw [infinityAffineIso, Iso.trans_inv, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  exact polynomialFibreIso_inv_snd K L ρ

def polynomialChart (b : Bool) : Spec (CommRingCat.of (Polynomial L)) ⟶ Fibre K L ρ :=
  (infinityAffineIso K L ρ b).inv ≫ infinityToFibre K L ρ b

scoped instance polynomialChart_open (b : Bool) : IsOpenImmersion (polynomialChart K L ρ b) := by
  dsimp only [polynomialChart]
  infer_instance
open scoped WP.Geometry.GeneralFieldFibre

@[reassoc] theorem polynomialChart_total (b : Bool) : polynomialChart K L ρ b ≫ toTotal K L ρ =
    Spec.map (CommRingCat.ofHom (coefficientEvaluation K L ρ)) ≫
      ProjectiveZeroFiber.familyInfinityEmbedding K b := by
  rw [polynomialChart, Category.assoc, infinityChart_square, ← Category.assoc,
    infinityAffineIso_inv_polynomial]

@[reassoc] theorem polynomialChart_ground (b : Bool) : polynomialChart K L ρ b ≫
    structureMorphism K L ρ = Spec.map (CommRingCat.ofHom (algebraMap L (Polynomial L))) :=
  infinityAffineIso_inv_ground K L ρ b

@[reassoc] theorem polynomialChart_K (b : Bool) : polynomialChart K L ρ b ≫ toTotal K L ρ ≫
    ProjectiveSmoothing.groundMorphism K =
      Spec.map (CommRingCat.ofHom ((Polynomial.C : L →+* Polynomial L).comp (groundMap K L ρ))) := by
  rw [ground_square, polynomialChart_ground_assoc, ← Spec.map_comp]
  rfl

def chartOpen (i : Fin 3) : (Fibre K L ρ).Opens :=
  toTotal K L ρ ⁻¹ᵁ ProjectiveSmoothing.standardChart K i

def infinityOpen (b : Bool) : (Fibre K L ρ).Opens :=
  chartOpen K L ρ (ProjectiveNodeComponents.activeIndex b)

theorem polynomialChart_range (b : Bool) : (polynomialChart K L ρ b).opensRange =
    infinityOpen K L ρ b := by
  change ((infinityAffineIso K L ρ b).inv ≫ infinityToFibre K L ρ b).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  change (pullback.fst (toTotal K L ρ) (ProjectiveZeroFiber.familyInfinityEmbedding K b)).opensRange = _
  rw [Scheme.Hom.opensRange_pullbackFst, ProjectiveZeroFiber.familyInfinityEmbedding_range]
  rfl

def scalarCoordinates (b : Bool) : Fin 3 → Polynomial L :=
  if b then ![C (scalarValue K L ρ) * X ^ 2, 1, X] else ![1, C (scalarValue K L ρ) * X ^ 2, X]

theorem polynomialChart_preimage_standard (b : Bool) (i : Fin 3) : polynomialChart K L ρ b ⁻¹ᵁ
    chartOpen K L ρ i = PrimeSpectrum.basicOpen (scalarCoordinates K L ρ b i) := by
  rw [chartOpen, ← Scheme.Hom.comp_preimage, polynomialChart_total]
  erw [Scheme.Hom.comp_preimage, ProjectiveMarkedSmoothing.infinityEmbedding_preimage_chart,
    SpecMap_preimage_basicOpen]
  congr 1
  change coefficientEvaluation K L ρ (ProjectiveMarkedSmoothing.infinityCoordinates K b i) = _
  fin_cases i <;> cases b <;> simp [coefficientEvaluation, scalarCoordinates, scalarValue,
    ProjectiveMarkedSmoothing.infinityCoordinates]

end WP.Geometry.GeneralFieldFibre
