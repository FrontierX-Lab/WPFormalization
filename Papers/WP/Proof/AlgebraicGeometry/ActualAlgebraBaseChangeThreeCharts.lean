import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeParameterNormalForm
import Papers.WP.Proof.Geometry.Node.ScalarPolynomialCharts
import Papers.WP.Proof.Geometry.Node.ProjectiveNodeComponentCharts

/-! Actual arbitrary-commutative-ring base change of the original three-chart family.
The polynomial chart pullback argument generalizes the already proved field chart diagrams;
all actual morphisms and structural coefficient maps remain in the categorical pullback. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
open Polynomial _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry
open scoped Polynomial.Bivariate TensorProduct
  WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing
universe u
variable (K L : Type u) [Field K] [CommRing L] (ρ : Polynomial K →+* L)

/-- The actual categorical pullback, with no field or flatness requirement on L. -/
def groundMap : K →+* L := ρ.comp Polynomial.C
def scalarValue : L := ρ X
abbrev pointAlgebra : Algebra (Polynomial K) L := ρ.toAlgebra

def fieldPoint : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom ρ)
abbrev Fibre := pullback (ProjectiveSmoothing.structureMorphism K) (fieldPoint K L ρ)
def toTotal : Fibre K L ρ ⟶ ProjectiveSmoothing.totalScheme K := pullback.fst _ _
def structureMorphism : Fibre K L ρ ⟶ Spec (CommRingCat.of L) := pullback.snd _ _

@[reassoc] theorem base_square : toTotal K L ρ ≫ ProjectiveSmoothing.structureMorphism K =
    structureMorphism K L ρ ≫ fieldPoint K L ρ := pullback.condition

@[reassoc] theorem ground_square : toTotal K L ρ ≫ ProjectiveSmoothing.groundMorphism K =
    structureMorphism K L ρ ≫ Spec.map (CommRingCat.ofHom (groundMap K L ρ)) := by
  rw [ProjectiveSmoothing.groundMorphism, base_square_assoc, fieldPoint, ← Spec.map_comp]
  rfl

abbrev InfinityChart (b : Bool) := pullback (toTotal K L ρ)
  (ProjectiveZeroFiber.familyInfinityEmbedding K b)
def infinityToFibre (b : Bool) : InfinityChart K L ρ b ⟶ Fibre K L ρ := pullback.fst _ _
def infinityToPolynomial (b : Bool) : InfinityChart K L ρ b ⟶
    Spec (CommRingCat.of (Polynomial (Polynomial K))) := pullback.snd _ _

scoped instance infinityToFibre_open (b : Bool) : IsOpenImmersion (infinityToFibre K L ρ b) := by
  dsimp only [infinityToFibre]
  infer_instance
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

@[reassoc] theorem infinityChart_square (b : Bool) : infinityToFibre K L ρ b ≫ toTotal K L ρ =
    infinityToPolynomial K L ρ b ≫ ProjectiveZeroFiber.familyInfinityEmbedding K b :=
  pullback.condition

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
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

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
      Spec.map (CommRingCat.ofHom
        ((Polynomial.C : L →+* Polynomial L).comp (groundMap K L ρ))) := by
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
  change (pullback.fst (toTotal K L ρ)
    (ProjectiveZeroFiber.familyInfinityEmbedding K b)).opensRange = _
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


local instance parameterAlgebra : Algebra K[X] K[X][Y] :=
  WP.AlgebraicGeometry.UniversalSmoothing.parameterAlgebra K
local instance parameterModule : Module K[X] K[X][Y] :=
  WP.AlgebraicGeometry.UniversalSmoothing.parameterModule K
local instance parameterSMul : SMul K[X] K[X][Y] :=
  WP.AlgebraicGeometry.UniversalSmoothing.parameterSMul K

abbrev AffineQuotient := NodeTensor.CoordinateRing L (scalarValue K L ρ)
def affineQuotientMap : K[X][Y] →+* AffineQuotient K L ρ := by
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  exact NodeTensor.toQuotient K L

def tensorEquiv :
  letI : Algebra (Polynomial K) K[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  K[X][Y] ⊗[Polynomial K] L ≃ₐ[L] AffineQuotient K L ρ := by
  letI : Algebra (Polynomial K) K[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  exact WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor.rightTensorEquiv K L

theorem tensorEquiv_tmul (f : K[X][Y]) (a : L) :
  let : Algebra (Polynomial K) K[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterAlgebra K
  let : Module (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterModule K
  let : SMul (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterSMul K
  let : Algebra (Polynomial K) L := pointAlgebra K L ρ
  let : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  let : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  let : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  tensorEquiv K L ρ (f ⊗ₜ[Polynomial K] a) =
    algebraMap L (AffineQuotient K L ρ) a * affineQuotientMap K L ρ f := by
  let : Algebra (Polynomial K) K[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterAlgebra K
  let : Module (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterModule K
  let : SMul (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterSMul K
  let : Algebra (Polynomial K) L := pointAlgebra K L ρ
  let : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  let : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  let : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  exact WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor.rightTensorEquiv_tmul K L f a

theorem tensorEquiv_comp_left :
  let : Algebra (Polynomial K) K[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterAlgebra K
  let : Module (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterModule K
  let : SMul (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterSMul K
  let : Algebra (Polynomial K) L := pointAlgebra K L ρ
  let : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  let : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  let : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  (tensorEquiv K L ρ).toRingHom.comp
    (Algebra.TensorProduct.includeLeftRingHom : K[X][Y] →+* K[X][Y] ⊗[Polynomial K] L) =
      affineQuotientMap K L ρ := by
  let : Algebra (Polynomial K) K[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterAlgebra K
  let : Module (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterModule K
  let : SMul (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterSMul K
  let : Algebra (Polynomial K) L := pointAlgebra K L ρ
  let : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  let : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  let : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  apply RingHom.ext
  intro f
  change tensorEquiv K L ρ (f ⊗ₜ[Polynomial K] (1 : L)) = _
  rw [tensorEquiv_tmul, map_one, one_mul]

theorem tensorEquiv_comp_right :
  let : Algebra (Polynomial K) K[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterAlgebra K
  let : Module (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterModule K
  let : SMul (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterSMul K
  let : Algebra (Polynomial K) L := pointAlgebra K L ρ
  let : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  let : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  let : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  (tensorEquiv K L ρ).toRingHom.comp
    (Algebra.TensorProduct.includeRight : L →ₐ[Polynomial K] K[X][Y] ⊗[Polynomial K] L).toRingHom =
      algebraMap L (AffineQuotient K L ρ) := by
  let : Algebra (Polynomial K) K[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterAlgebra K
  let : Module (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterModule K
  let : SMul (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterSMul K
  let : Algebra (Polynomial K) L := pointAlgebra K L ρ
  let : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  let : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  let : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  apply RingHom.ext
  intro a
  change tensorEquiv K L ρ ((1 : K[X][Y]) ⊗ₜ[Polynomial K] a) = _
  rw [tensorEquiv_tmul, map_one, mul_one]

abbrev ZChart := pullback (toTotal K L ρ) (ProjectiveZeroFiber.familyZEmbedding K)
def zToFibre : ZChart K L ρ ⟶ Fibre K L ρ := pullback.fst _ _
def zToPlane : ZChart K L ρ ⟶ Spec (CommRingCat.of K[X][Y]) := pullback.snd _ _

scoped instance zToFibre_open : IsOpenImmersion (zToFibre K L ρ) := by
  dsimp only [zToFibre]
  infer_instance
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

@[reassoc] theorem zChart_square : zToFibre K L ρ ≫ toTotal K L ρ =
    zToPlane K L ρ ≫ ProjectiveZeroFiber.familyZEmbedding K := pullback.condition

theorem zChart_isPullback : IsPullback (zToPlane K L ρ)
    (zToFibre K L ρ ≫ structureMorphism K L ρ) (NodeSmoothing.smoothingMorphism K)
      (fieldPoint K L ρ) := by
  have h := (IsPullback.of_hasPullback (toTotal K L ρ)
    (ProjectiveZeroFiber.familyZEmbedding K)).flip.paste_vert
      (IsPullback.of_hasPullback (ProjectiveSmoothing.structureMorphism K) (fieldPoint K L ρ))
  change IsPullback (zToPlane K L ρ) (zToFibre K L ρ ≫ structureMorphism K L ρ)
    (ProjectiveZeroFiber.familyZEmbedding K ≫ ProjectiveSmoothing.structureMorphism K)
      (fieldPoint K L ρ) at h
  rw [ProjectiveZeroFiber.familyZEmbedding_base] at h
  exact h

abbrev AffineFibre := pullback (NodeSmoothing.smoothingMorphism K) (fieldPoint K L ρ)
def zChartAffineFibreIso : ZChart K L ρ ≅ AffineFibre K L ρ := (zChart_isPullback K L ρ).isoPullback

def affineFibreQuotientIso : AffineFibre K L ρ ≅ Spec (CommRingCat.of (AffineQuotient K L ρ)) := by
  letI : Algebra (Polynomial K) K[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  exact _root_.AlgebraicGeometry.pullbackSpecIso (Polynomial K) K[X][Y] L ≪≫
    Scheme.Spec.mapIso (tensorEquiv K L ρ).symm.toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem affineFibreQuotientIso_inv_fst : (affineFibreQuotientIso K L ρ).inv ≫
    pullback.fst (NodeSmoothing.smoothingMorphism K) (fieldPoint K L ρ) =
      Spec.map (CommRingCat.ofHom (affineQuotientMap K L ρ)) := by
  let : Algebra (Polynomial K) K[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterAlgebra K
  let : Module (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterModule K
  let : SMul (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterSMul K
  let : Algebra (Polynomial K) L := pointAlgebra K L ρ
  let : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  let : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  let : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  rw [affineFibreQuotientIso, Iso.trans_inv, Category.assoc]
  change Spec.map (CommRingCat.ofHom (tensorEquiv K L ρ).toRingHom) ≫
    (_root_.AlgebraicGeometry.pullbackSpecIso (Polynomial K) K[X][Y] L).inv ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) K[X][Y])))
        (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) L))) = _
  rw [_root_.AlgebraicGeometry.pullbackSpecIso_inv_fst]
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (tensorEquiv_comp_left K L ρ)

@[reassoc] theorem affineFibreQuotientIso_inv_snd : (affineFibreQuotientIso K L ρ).inv ≫
    pullback.snd (NodeSmoothing.smoothingMorphism K) (fieldPoint K L ρ) =
      Spec.map (CommRingCat.ofHom (algebraMap L (AffineQuotient K L ρ))) := by
  let : Algebra (Polynomial K) K[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterAlgebra K
  let : Module (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterModule K
  let : SMul (Polynomial K) K[X][Y] := WP.AlgebraicGeometry.UniversalSmoothing.parameterSMul K
  let : Algebra (Polynomial K) L := pointAlgebra K L ρ
  let : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  let : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  let : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  rw [affineFibreQuotientIso, Iso.trans_inv, Category.assoc]
  change Spec.map (CommRingCat.ofHom (tensorEquiv K L ρ).toRingHom) ≫
    (_root_.AlgebraicGeometry.pullbackSpecIso (Polynomial K) K[X][Y] L).inv ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) K[X][Y])))
        (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) L))) = _
  rw [_root_.AlgebraicGeometry.pullbackSpecIso_inv_snd]
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (tensorEquiv_comp_right K L ρ)

def zChartQuotientIso : ZChart K L ρ ≅ Spec (CommRingCat.of (AffineQuotient K L ρ)) :=
  zChartAffineFibreIso K L ρ ≪≫ affineFibreQuotientIso K L ρ

@[reassoc] theorem zChartQuotientIso_inv_plane : (zChartQuotientIso K L ρ).inv ≫ zToPlane K L ρ =
    Spec.map (CommRingCat.ofHom (affineQuotientMap K L ρ)) := by
  have h := (zChart_isPullback K L ρ).isoPullback_hom_fst
  change (zChartAffineFibreIso K L ρ).hom ≫
    pullback.fst (NodeSmoothing.smoothingMorphism K) (fieldPoint K L ρ) = _ at h
  rw [zChartQuotientIso, Iso.trans_inv, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  exact affineFibreQuotientIso_inv_fst K L ρ

@[reassoc] theorem zChartQuotientIso_inv_ground : (zChartQuotientIso K L ρ).inv ≫ zToFibre K L ρ ≫
    structureMorphism K L ρ =
      Spec.map (CommRingCat.ofHom (algebraMap L (AffineQuotient K L ρ))) := by
  have h := (zChart_isPullback K L ρ).isoPullback_hom_snd
  change (zChartAffineFibreIso K L ρ).hom ≫
    pullback.snd (NodeSmoothing.smoothingMorphism K) (fieldPoint K L ρ) = _ at h
  rw [zChartQuotientIso, Iso.trans_inv, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  exact affineFibreQuotientIso_inv_snd K L ρ

def quotientChart : Spec (CommRingCat.of (AffineQuotient K L ρ)) ⟶ Fibre K L ρ :=
  (zChartQuotientIso K L ρ).inv ≫ zToFibre K L ρ
scoped instance quotientChart_open : IsOpenImmersion (quotientChart K L ρ) := by
  dsimp only [quotientChart]
  infer_instance
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

@[reassoc] theorem quotientChart_total : quotientChart K L ρ ≫ toTotal K L ρ =
    Spec.map (CommRingCat.ofHom (affineQuotientMap K L ρ)) ≫
      ProjectiveZeroFiber.familyZEmbedding K := by
  rw [quotientChart, Category.assoc, zChart_square, ← Category.assoc, zChartQuotientIso_inv_plane]

@[reassoc] theorem quotientChart_ground : quotientChart K L ρ ≫ structureMorphism K L ρ =
    Spec.map (CommRingCat.ofHom (algebraMap L (AffineQuotient K L ρ))) :=
  zChartQuotientIso_inv_ground K L ρ

@[reassoc] theorem quotientChart_K : quotientChart K L ρ ≫ toTotal K L ρ ≫
    ProjectiveSmoothing.groundMorphism K =
      Spec.map (CommRingCat.ofHom
        ((algebraMap L (AffineQuotient K L ρ)).comp (groundMap K L ρ))) := by
  rw [ground_square, quotientChart_ground_assoc, ← Spec.map_comp]
  rfl

theorem quotientChart_range : (quotientChart K L ρ).opensRange = chartOpen K L ρ 2 := by
  change ((zChartQuotientIso K L ρ).inv ≫ zToFibre K L ρ).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  change (pullback.fst (toTotal K L ρ) (ProjectiveZeroFiber.familyZEmbedding K)).opensRange = _
  rw [Scheme.Hom.opensRange_pullbackFst, ProjectiveZeroFiber.familyZEmbedding_range]
  rfl

theorem chartOpens_cover : ⨆ i : Fin 3, chartOpen K L ρ i = ⊤ :=
  Scheme.Hom.iSup_preimage_eq_top _ (ProjectiveSmoothing.standardCharts_cover K)

def chartModel : Fin 3 → Scheme :=
  ![Spec (CommRingCat.of (Polynomial L)), Spec (CommRingCat.of (Polynomial L)),
    Spec (CommRingCat.of (AffineQuotient K L ρ))]
def chartMap : (i : Fin 3) → chartModel K L ρ i ⟶ Fibre K L ρ :=
  Fin.cases (polynomialChart K L ρ false)
    (Fin.cases (polynomialChart K L ρ true)
      (Fin.cases (quotientChart K L ρ) (fun i => False.elim (Nat.not_lt_zero _ i.isLt))))
scoped instance chartMap_open (i : Fin 3) : IsOpenImmersion (chartMap K L ρ i) := by
  fin_cases i
  · exact polynomialChart_open K L ρ false
  · exact polynomialChart_open K L ρ true
  · exact quotientChart_open K L ρ
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

theorem chartMap_range (i : Fin 3) : (chartMap K L ρ i).opensRange = chartOpen K L ρ i := by
  fin_cases i
  · exact polynomialChart_range K L ρ false
  · exact polynomialChart_range K L ρ true
  · exact quotientChart_range K L ρ

def chartCover : (Fibre K L ρ).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 3) (chartModel K L ρ) (chartMap K L ρ) (by
    intro x
    have hx : x ∈ ⨆ i : Fin 3, chartOpen K L ρ i := by rw [chartOpens_cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    rw [← chartMap_range] at hi
    obtain ⟨y, hy⟩ := hi
    exact ⟨i, y, hy⟩) (by intro i; infer_instance)



@[simp] theorem affineQuotientMap_inner : affineQuotientMap K L ρ (NodeAlgebra.innerX K) =
    Ideal.Quotient.mk (NodeTensor.equationIdeal L (scalarValue K L ρ)) (NodeAlgebra.innerX L) := by
  let : Algebra (Polynomial K) L := pointAlgebra K L ρ
  let : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  let : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  exact NodeTensor.toQuotient_inner K L

@[simp] theorem affineQuotientMap_outer : affineQuotientMap K L ρ (NodeAlgebra.outerY K) =
    Ideal.Quotient.mk (NodeTensor.equationIdeal L (scalarValue K L ρ)) (NodeAlgebra.outerY L) := by
  let : Algebra (Polynomial K) L := pointAlgebra K L ρ
  let : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  let : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  exact NodeTensor.toQuotient_outer K L

def quotientCoordinates : Fin 3 → AffineQuotient K L ρ :=
  ![Ideal.Quotient.mk (NodeTensor.equationIdeal L (scalarValue K L ρ)) (NodeAlgebra.innerX L),
    Ideal.Quotient.mk (NodeTensor.equationIdeal L (scalarValue K L ρ)) (NodeAlgebra.outerY L), 1]

theorem quotientChart_preimage_standard (i : Fin 3) : quotientChart K L ρ ⁻¹ᵁ chartOpen K L ρ i =
    PrimeSpectrum.basicOpen (quotientCoordinates K L ρ i) := by
  rw [chartOpen, ← Scheme.Hom.comp_preimage, quotientChart_total]
  erw [Scheme.Hom.comp_preimage, ProjectiveMarkedSmoothing.zEmbedding_preimage_chart,
    SpecMap_preimage_basicOpen]
  congr 1
  change affineQuotientMap K L ρ (![NodeAlgebra.innerX K, NodeAlgebra.outerY K, 1] i) = _
  fin_cases i
  · exact affineQuotientMap_inner K L ρ
  · exact affineQuotientMap_outer K L ρ
  · exact map_one _

/-- The outer intersection is genuinely contained in Z, even for zero-divisors.
Its pullback to X is D(a*u^2), which is contained in D(u). -/
theorem infinity_intersection_le_central :
    infinityOpen K L ρ false ⊓ infinityOpen K L ρ true ≤ chartOpen K L ρ 2 := by
  intro z hz
  have hx : z ∈ (polynomialChart K L ρ false).opensRange := by
    rw [polynomialChart_range]
    exact hz.1
  obtain ⟨t, rfl⟩ := hx
  have hy' : t ∈ polynomialChart K L ρ false ⁻¹ᵁ chartOpen K L ρ 1 := hz.2
  rw [polynomialChart_preimage_standard] at hy'
  have hy : t ∈ PrimeSpectrum.basicOpen (C (scalarValue K L ρ) * (X : Polynomial L) ^ 2) := by
    simpa [scalarCoordinates] using hy'
  have ht : t ∈ PrimeSpectrum.basicOpen (X : Polynomial L) := by
    have h := (PrimeSpectrum.basicOpen_mul_le_right
      (C (scalarValue K L ρ)) ((X : Polynomial L) ^ 2)) hy
    rwa [PrimeSpectrum.basicOpen_pow _ 2 (by decide)] at h
  change t ∈ polynomialChart K L ρ false ⁻¹ᵁ chartOpen K L ρ 2
  rw [polynomialChart_preimage_standard]
  change t ∈ PrimeSpectrum.basicOpen (X : Polynomial L)
  exact ht

end WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
