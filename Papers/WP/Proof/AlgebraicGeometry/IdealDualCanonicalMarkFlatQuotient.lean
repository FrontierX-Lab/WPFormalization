import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalLineFlat
import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalMarkRestriction
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjRestrictionPullback

/-! The canonical marking cokernel under flat change of its actual closed marking ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open TensorProduct
open scoped TensorProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  (I : Ideal R) [Module.FinitePresentation R I]

private abbrev J := I.map (algebraMap R S)
private abbrev K := R ⧸ I
private abbrev K' := S ⧸ J (S := S) I
private abbrev D := Module.Dual R I
private abbrev Q := IdealDualCoefficientCokernel I
private abbrev Q' := IdealDualCoefficientCokernel (J (S := S) I)

/-- The induced coefficient map on the original closed marking rings. -/
abbrev idealDualClosedMarkBaseMap : K I →+* K' (S := S) I :=
  algebraMap (K I) (K' (S := S) I)

local instance markingCokernelTower : IsScalarTower R (K I) (Q I) :=
  IsScalarTower.of_algebraMap_smul (idealDualCoefficientCokernel_quotient_smul I)

private def dualChange : D I →ₛₗ[algebraMap R S] Module.Dual S (J (S := S) I) where
  toFun f := flatIdealDualBaseChange I ((1 : S) ⊗ₜ[R] f)
  map_add' f g := by rw [tmul_add, map_add]
  map_smul' r f := by
    rw [← TensorProduct.smul_tmul r (1 : S) f, Algebra.smul_def, mul_one]
    change flatIdealDualBaseChange I (algebraMap R S r ⊗ₜ[R] f) =
      algebraMap R S r • flatIdealDualBaseChange I ((1 : S) ⊗ₜ[R] f)
    rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]

private theorem dualChange_coefficient (r : R) :
    dualChange (S := S) I (idealDualCoefficientInclusion I r) =
      idealDualCoefficientInclusion (J (S := S) I) (algebraMap R S r) := by
  change flatIdealDualBaseChange I ((1 : S) ⊗ₜ[R] idealDualCoefficientInclusion I r) = _
  rw [flatIdealDualBaseChange_coefficientInclusion, one_mul]

private def quotientLineChange : Q I →ₛₗ[idealDualClosedMarkBaseMap (S := S) I] Q' (S := S) I :=
  idealDualCanonicalMarkRestriction I (J (S := S) I) (algebraMap R S)
    (fun _ h => Ideal.mem_map_of_mem _ h) (dualChange (S := S) I) (dualChange_coefficient (S := S) I)

local instance changedMarkLineModule : Module (K I) (Q' (S := S) I) :=
  Module.compHom _ (idealDualClosedMarkBaseMap (S := S) I)
local instance changedMarkLineTower : IsScalarTower (K I) (K' (S := S) I) (Q' (S := S) I) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

private def lineChangeOverQuotient : Q I →ₗ[K I] Q' (S := S) I where
  toFun := quotientLineChange (S := S) I
  map_add' := (quotientLineChange (S := S) I).map_add
  map_smul' := (quotientLineChange (S := S) I).map_smulₛₗ

private def extendLineChange :
    (K' (S := S) I ⊗[K I] Q I) →ₗ[K' (S := S) I] Q' (S := S) I :=
  AlgebraTensorModule.lift <|
    LinearMap.toSpanSingleton (K' (S := S) I) (Q I →ₗ[K I] Q' (S := S) I)
      (lineChangeOverQuotient (S := S) I)

private def quotientTensorMap :
    (S ⊗[R] Q I) →ₗ[S] K' (S := S) I ⊗[K I] Q I :=
  (TensorProduct.mapOfCompatibleSMul (K I) R S (K' (S := S) I) (Q I)).comp
    (AlgebraTensorModule.map (Algebra.linearMap S (K' (S := S) I)) LinearMap.id)

omit [Module.Flat R S] [Module.FinitePresentation R I] in
private theorem quotientTensorMap_surjective : Function.Surjective (quotientTensorMap (S := S) I) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s q =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact ⟨r ⊗ₜ[R] q, rfl⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

private theorem quotientTensorMap_comparison (x : S ⊗[R] Q I) :
    extendLineChange (S := S) I (quotientTensorMap (S := S) I x) =
      idealDualCanonicalCokernelTensor I S x := by
  induction x using TensorProduct.inductionOn with
  | tmul s q =>
    obtain ⟨F, rfl⟩ := idealDualCanonicalQuotient_surjective I q
    change Ideal.Quotient.mk (J (S := S) I) s •
        quotientLineChange (S := S) I (idealDualCanonicalQuotient I F) =
      idealDualCanonicalCokernelTensor I S (s ⊗ₜ[R] idealDualCanonicalQuotient I F)
    rw [quotientLineChange, idealDualCanonicalMarkRestriction_quotient, idealDualCanonicalCokernelTensor_tmul]
    change Ideal.Quotient.mk (J (S := S) I) s •
        idealDualCanonicalQuotient (J (S := S) I)
          (flatIdealDualBaseChange I ((1 : S) ⊗ₜ[R] F)) =
      idealDualCanonicalQuotient (J (S := S) I) (flatIdealDualBaseChange I (s ⊗ₜ[R] F))
    rw [← LinearMap.map_smulₛₗ, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- Flat base change on the original affine curve induces the canonical tensor
base change of its actual marking cokernel on the closed marking. -/
def idealDualCanonicalLineQuotientBaseChange :
    (K' (S := S) I ⊗[K I] Q I) ≃ₗ[K' (S := S) I] Q' (S := S) I := by
  let f := extendLineChange (S := S) I
  let g := quotientTensorMap (S := S) I
  have h (x : S ⊗[R] Q I) : f (g x) = idealDualCanonicalCokernelTensor I S x :=
    quotientTensorMap_comparison (S := S) I x
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨x, rfl⟩ := quotientTensorMap_surjective (S := S) I a
    obtain ⟨y, rfl⟩ := quotientTensorMap_surjective (S := S) I b
    exact congrArg g ((idealDualCanonicalCokernelTensor I S).injective
      ((h x).symm.trans (hab.trans (h y))))
  · intro y
    obtain ⟨x, hx⟩ := (idealDualCanonicalCokernelTensor I S).surjective y
    exact ⟨g x, (h x).trans hx⟩

omit [Module.FinitePresentation R I] in
/-- The coordinate ring of the changed closed mark is flat over its original
coefficient quotient ring. -/
theorem idealDualClosedMarkBaseMap_flat :
    Module.Flat (K I) (K' (S := S) I) :=
  Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toLinearEquiv

private theorem dualChange_span : Submodule.span S (Set.range (dualChange (S := S) I)) = ⊤ := by
  let V := Submodule.span S (Set.range (dualChange (S := S) I))
  let e := flatIdealDualBaseChange (S := S) I
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨x, rfl⟩ := e.surjective z
  change e x ∈ V
  induction x using TensorProduct.inductionOn with
  | tmul s z =>
    have hz : e ((1 : S) ⊗ₜ[R] z) ∈ V := Submodule.subset_span ⟨z, rfl⟩
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
    exact V.smul_mem s hz
  | add x y hx hy => rw [map_add]; exact V.add_mem hx hy

/-- The actual projective restriction on dual ideals under a flat scalar map. -/
def idealDualFlatProjRestriction :
    intrinsicSymmetricProj S (Module.Dual S (J (S := S) I)) ⟶ intrinsicSymmetricProj R (D I) :=
  intrinsicSymmetricProjRestriction (algebraMap R S) (dualChange I) (dualChange_span I)

/-- The original ideal-dual projective restriction is Cartesian under the actual flat map. -/
theorem idealDualFlatProjRestriction_isPullback :
    IsPullback (idealDualFlatProjRestriction (S := S) I)
      (intrinsicSymmetricProj_toBase S (Module.Dual S (J (S := S) I)))
      (intrinsicSymmetricProj_toBase R (D I)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  intrinsicSymmetricProjRestriction_isPullback (dualChange I) (dualChange_span I)
    (flatIdealDualBaseChange I) (fun _ => rfl)

/-- The actual canonical marked quotient section is compatible with the
Cartesian projective restriction on every actual flat affine change. -/
theorem idealDualCanonicalMark_flatNaturality
    (e : Q I ≃ₗ[K I] K I) (e' : Q' (S := S) I ≃ₗ[K' (S := S) I] K' (S := S) I) :
    idealDualCanonicalMark (J (S := S) I) e' ≫ idealDualFlatProjRestriction I =
      Spec.map (CommRingCat.ofHom (idealDualClosedMarkBaseMap (S := S) I)) ≫ idealDualCanonicalMark I e :=
  idealDualCanonicalMark_naturality I _ _ (fun _ hz => Ideal.mem_map_of_mem _ hz) (dualChange I)
    (dualChange_coefficient I) (dualChange_span I) e e'

end WP.AlgebraicGeometry
