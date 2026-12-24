import Papers.WP.Proof.Geometry.Node.ProjectiveZeroComparison
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Exact scalar base change of B[z] at T=0. Only K receives the origin
B-algebra; the coefficient B-algebra of B[z] is the original one. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace WP.Geometry.ProjectiveInfinityZero
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
section General
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

def polynomialTensorEquiv : Polynomial R ⊗[R] A ≃+* Polynomial A :=
  (Algebra.TensorProduct.comm R (Polynomial R) A).toRingEquiv.trans
    (polyEquivTensor R A).symm.toRingEquiv

@[simp] theorem polynomialTensorEquiv_tmul (p : Polynomial R) (a : A) :
    polynomialTensorEquiv R A (p ⊗ₜ[R] a) = a • p.map (algebraMap R A) := by
  change (polyEquivTensor R A).symm (a ⊗ₜ[R] p) = _
  exact polyEquivTensor_symm_apply_tmul_eq_smul _ _ _ _
end General

variable (K : Type*) [CommRing K]
abbrev Base := Polynomial K
scoped instance originAlgebra : Algebra (Base K) K := (NodeAlgebra.atOrigin K).toAlgebra
scoped instance originModule : Module (Base K) K := (NodeAlgebra.atOrigin K).toAlgebra.toModule
scoped instance originSMul : SMul (Base K) K := (NodeAlgebra.atOrigin K).toAlgebra.toSMul
open scoped WP.Geometry.ProjectiveInfinityZero

abbrev TensorRing := Polynomial (Base K) ⊗[Base K] K

def tensorPolynomialEquiv : TensorRing K ≃+* Polynomial K :=
  polynomialTensorEquiv (Base K) K

@[simp] theorem tensorPolynomialEquiv_tmul (p : Polynomial (Base K)) (c : K) :
    tensorPolynomialEquiv K (p ⊗ₜ[Base K] c) = c • p.map (NodeAlgebra.atOrigin K) :=
  polynomialTensorEquiv_tmul (Base K) K p c

def evaluation : Polynomial (Base K) →+* Polynomial K :=
  Polynomial.mapRingHom (NodeAlgebra.atOrigin K).toRingHom

theorem tensorPolynomialEquiv_left :
    (tensorPolynomialEquiv K).toRingHom.comp Algebra.TensorProduct.includeLeftRingHom =
      evaluation K := by
  apply RingHom.ext
  intro p
  change tensorPolynomialEquiv K (p ⊗ₜ[Base K] 1) = _
  simp only [tensorPolynomialEquiv_tmul, one_smul]
  rfl

theorem tensorPolynomialEquiv_right :
    (tensorPolynomialEquiv K).toRingHom.comp
      (Algebra.TensorProduct.includeRight : K →ₐ[Base K] TensorRing K).toRingHom =
        algebraMap K (Polynomial K) := by
  apply RingHom.ext
  intro c
  change tensorPolynomialEquiv K ((1 : Polynomial (Base K)) ⊗ₜ[Base K] c) = _
  simp [Algebra.smul_def]

def evaluationMorphism : Spec (CommRingCat.of (Polynomial K)) ⟶
    Spec (CommRingCat.of (Polynomial (Base K))) := Spec.map (CommRingCat.ofHom (evaluation K))
def polynomialBase : Spec (CommRingCat.of (Polynomial (Base K))) ⟶
    Spec (CommRingCat.of (Base K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Base K) (Polynomial (Base K))))
def polynomialGround : Spec (CommRingCat.of (Polynomial K)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))

abbrev PolynomialZeroFiber := pullback (polynomialBase K) (ProjectiveZeroFiber.zeroPoint K)

def polynomialZeroFiberIso : PolynomialZeroFiber K ≅ Spec (CommRingCat.of (Polynomial K)) :=
  AlgebraicGeometry.pullbackSpecIso (Base K) (Polynomial (Base K)) K ≪≫
    Scheme.Spec.mapIso (tensorPolynomialEquiv K).symm.toCommRingCatIso.op

@[reassoc] theorem polynomialZeroFiberIso_inv_fst : (polynomialZeroFiberIso K).inv ≫
    pullback.fst (polynomialBase K) (ProjectiveZeroFiber.zeroPoint K) = evaluationMorphism K := by
  have h : (AlgebraicGeometry.pullbackSpecIso (Base K) (Polynomial (Base K)) K).inv ≫
      pullback.fst (polynomialBase K) (ProjectiveZeroFiber.zeroPoint K) =
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) :=
    AlgebraicGeometry.pullbackSpecIso_inv_fst (Base K) (Polynomial (Base K)) K
  rw [polynomialZeroFiberIso, Iso.trans_inv, Category.assoc, h]
  change Spec.map (CommRingCat.ofHom (tensorPolynomialEquiv K).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (tensorPolynomialEquiv_left K)

@[reassoc] theorem polynomialZeroFiberIso_inv_snd : (polynomialZeroFiberIso K).inv ≫
    pullback.snd (polynomialBase K) (ProjectiveZeroFiber.zeroPoint K) = polynomialGround K := by
  have h : (AlgebraicGeometry.pullbackSpecIso (Base K) (Polynomial (Base K)) K).inv ≫
      pullback.snd (polynomialBase K) (ProjectiveZeroFiber.zeroPoint K) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : K →ₐ[Base K] TensorRing K).toRingHom) :=
    AlgebraicGeometry.pullbackSpecIso_inv_snd (Base K) (Polynomial (Base K)) K
  rw [polynomialZeroFiberIso, Iso.trans_inv, Category.assoc, h]
  change Spec.map (CommRingCat.ofHom (tensorPolynomialEquiv K).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (tensorPolynomialEquiv_right K)

theorem polynomialZero_isPullback : IsPullback (evaluationMorphism K) (polynomialGround K)
    (polynomialBase K) (ProjectiveZeroFiber.zeroPoint K) := by
  apply IsPullback.of_iso_pullback _ (polynomialZeroFiberIso K).symm
    (polynomialZeroFiberIso_inv_fst K) (polynomialZeroFiberIso_inv_snd K)
  constructor
  rw [← polynomialZeroFiberIso_inv_fst, ← polynomialZeroFiberIso_inv_snd]
  simp only [Category.assoc, pullback.condition]

end WP.Geometry.ProjectiveInfinityZero
