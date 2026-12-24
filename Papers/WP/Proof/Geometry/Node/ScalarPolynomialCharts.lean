import Papers.WP.Proof.Geometry.Node.ProjectiveScalarInfinityFibres
import Papers.WP.Proof.Geometry.Node.ProjectiveSectionChartPreimages

/-! Actual scalar fibres of the original B[z] infinity charts are Spec K[z],
with unchanged coefficient action on B[z] and both categorical projections. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.NonzeroProjectiveLine
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing
  WP.Geometry.ProjectiveScalarFibre

section General
universe u
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

theorem polynomialTensor_left :
    (ProjectiveInfinityZero.polynomialTensorEquiv R A).toRingHom.comp
      Algebra.TensorProduct.includeLeftRingHom = Polynomial.mapRingHom (algebraMap R A) := by
  apply RingHom.ext
  intro p
  change ProjectiveInfinityZero.polynomialTensorEquiv R A (p ⊗ₜ[R] 1) = _
  simp only [ProjectiveInfinityZero.polynomialTensorEquiv_tmul, one_smul]
  rfl

theorem polynomialTensor_right :
    (ProjectiveInfinityZero.polynomialTensorEquiv R A).toRingHom.comp
      (Algebra.TensorProduct.includeRight : A →ₐ[R] Polynomial R ⊗[R] A).toRingHom =
        algebraMap A (Polynomial A) := by
  apply RingHom.ext
  intro a
  change ProjectiveInfinityZero.polynomialTensorEquiv R A ((1 : Polynomial R) ⊗ₜ[R] a) = _
  simp [ProjectiveInfinityZero.polynomialTensorEquiv_tmul, Algebra.smul_def]

def genericPolynomialFibreIso :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) ≅ Spec (CommRingCat.of (Polynomial A)) :=
  AlgebraicGeometry.pullbackSpecIso R (Polynomial R) A ≪≫
    Scheme.Spec.mapIso (ProjectiveInfinityZero.polynomialTensorEquiv R A).symm.toCommRingCatIso.op

@[reassoc] theorem genericPolynomialFibreIso_inv_fst : (genericPolynomialFibreIso R A).inv ≫
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) =
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R A))) := by
  rw [genericPolynomialFibreIso, Iso.trans_inv, Category.assoc,
    AlgebraicGeometry.pullbackSpecIso_inv_fst]
  change Spec.map (CommRingCat.ofHom (ProjectiveInfinityZero.polynomialTensorEquiv R A).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (polynomialTensor_left R A)

@[reassoc] theorem genericPolynomialFibreIso_inv_snd : (genericPolynomialFibreIso R A).inv ≫
    pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) =
        Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) := by
  rw [genericPolynomialFibreIso, Iso.trans_inv, Category.assoc,
    AlgebraicGeometry.pullbackSpecIso_inv_snd]
  change Spec.map (CommRingCat.ofHom (ProjectiveInfinityZero.polynomialTensorEquiv R A).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (polynomialTensor_right R A)
end General

variable (K : Type*) [Field K] (c : K)

def coefficientEvaluation : Polynomial (Polynomial K) →+* Polynomial K :=
  Polynomial.mapRingHom (Polynomial.aeval c : Polynomial K →ₐ[K] K).toRingHom

def scalarPolynomialIso : ProjectiveScalarFibre.PolynomialFibre K c ≅
    Spec (CommRingCat.of (Polynomial K)) := by
  letI : Algebra (Polynomial K) K := NodeFibreAt.scalarAlgebra K c
  letI : Module (Polynomial K) K := (NodeFibreAt.scalarAlgebra K c).toModule
  letI : SMul (Polynomial K) K := (NodeFibreAt.scalarAlgebra K c).toSMul
  exact genericPolynomialFibreIso (Polynomial K) K

@[reassoc] theorem scalarPolynomialIso_inv_fst : (scalarPolynomialIso K c).inv ≫
    pullback.fst (ProjectiveInfinityZero.polynomialBase K) (ProjectiveScalarFibre.scalarPoint K c) =
      Spec.map (CommRingCat.ofHom (coefficientEvaluation K c)) := by
  letI : Algebra (Polynomial K) K := NodeFibreAt.scalarAlgebra K c
  letI : Module (Polynomial K) K := (NodeFibreAt.scalarAlgebra K c).toModule
  letI : SMul (Polynomial K) K := (NodeFibreAt.scalarAlgebra K c).toSMul
  exact genericPolynomialFibreIso_inv_fst (Polynomial K) K

@[reassoc] theorem scalarPolynomialIso_inv_snd : (scalarPolynomialIso K c).inv ≫
    pullback.snd (ProjectiveInfinityZero.polynomialBase K) (ProjectiveScalarFibre.scalarPoint K c) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
  letI : Algebra (Polynomial K) K := NodeFibreAt.scalarAlgebra K c
  letI : Module (Polynomial K) K := (NodeFibreAt.scalarAlgebra K c).toModule
  letI : SMul (Polynomial K) K := (NodeFibreAt.scalarAlgebra K c).toSMul
  exact genericPolynomialFibreIso_inv_snd (Polynomial K) K

def infinityAffineIso (b : Bool) : ProjectiveScalarFibre.InfinityChart K c b ≅
    Spec (CommRingCat.of (Polynomial K)) :=
  ProjectiveScalarFibre.infinityPolynomialFibreIso K c b ≪≫ scalarPolynomialIso K c

@[reassoc] theorem infinityAffineIso_inv_polynomial (b : Bool) : (infinityAffineIso K c b).inv ≫
    ProjectiveScalarFibre.infinityToPolynomial K c b =
      Spec.map (CommRingCat.ofHom (coefficientEvaluation K c)) := by
  rw [infinityAffineIso, Iso.trans_inv, Category.assoc,
    ← ProjectiveScalarFibre.infinityPolynomialFibreIso_hom_fst, Iso.inv_hom_id_assoc]
  exact scalarPolynomialIso_inv_fst K c

@[reassoc] theorem infinityAffineIso_inv_ground (b : Bool) : (infinityAffineIso K c b).inv ≫
    ProjectiveScalarFibre.infinityToFibre K c b ≫ ProjectiveScalarFibre.structureMorphism K c =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
  rw [infinityAffineIso, Iso.trans_inv, Category.assoc,
    ← ProjectiveScalarFibre.infinityPolynomialFibreIso_hom_snd, Iso.inv_hom_id_assoc]
  exact scalarPolynomialIso_inv_snd K c

def polynomialChart (b : Bool) : Spec (CommRingCat.of (Polynomial K)) ⟶ ProjectiveScalarFibre.Fibre K c :=
  (infinityAffineIso K c b).inv ≫ ProjectiveScalarFibre.infinityToFibre K c b

scoped instance polynomialChart_open (b : Bool) : IsOpenImmersion (polynomialChart K c b) := by
  dsimp only [polynomialChart]
  letI : IsOpenImmersion (infinityAffineIso K c b).inv := inferInstance
  letI : IsOpenImmersion (ProjectiveScalarFibre.infinityToFibre K c b) := inferInstance
  infer_instance
open scoped WP.Geometry.NonzeroProjectiveLine

@[reassoc] theorem polynomialChart_total (b : Bool) : polynomialChart K c b ≫
    ProjectiveScalarFibre.toTotal K c =
      Spec.map (CommRingCat.ofHom (coefficientEvaluation K c)) ≫
        ProjectiveZeroFiber.familyInfinityEmbedding K b := by
  rw [polynomialChart, Category.assoc, ProjectiveScalarFibre.infinityChart_square,
    ← Category.assoc, infinityAffineIso_inv_polynomial]

@[reassoc] theorem polynomialChart_ground (b : Bool) : polynomialChart K c b ≫
    ProjectiveScalarFibre.structureMorphism K c =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) :=
  infinityAffineIso_inv_ground K c b

theorem polynomialChart_range (b : Bool) : (polynomialChart K c b).opensRange =
    ProjectiveScalarFibre.infinityOpen K c b := by
  change ((infinityAffineIso K c b).inv ≫
    ProjectiveScalarFibre.infinityToFibre K c b).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso,
    ProjectiveScalarFibre.infinityToFibre_range]

def scalarCoordinates (b : Bool) : Fin 3 → Polynomial K :=
  if b then ![C c * X ^ 2, 1, X] else ![1, C c * X ^ 2, X]

theorem polynomialChart_preimage_standard (b : Bool) (i : Fin 3) : polynomialChart K c b ⁻¹ᵁ
    ProjectiveScalarFibre.chartOpen K c i = PrimeSpectrum.basicOpen (scalarCoordinates K c b i) := by
  rw [ProjectiveScalarFibre.chartOpen, ← Scheme.Hom.comp_preimage, polynomialChart_total]
  erw [Scheme.Hom.comp_preimage, ProjectiveMarkedSmoothing.infinityEmbedding_preimage_chart,
    SpecMap_preimage_basicOpen]
  congr 1
  change coefficientEvaluation K c (ProjectiveMarkedSmoothing.infinityCoordinates K b i) = _
  fin_cases i <;> cases b <;> simp [coefficientEvaluation,
    ProjectiveMarkedSmoothing.infinityCoordinates, scalarCoordinates]

end WP.Geometry.NonzeroProjectiveLine
