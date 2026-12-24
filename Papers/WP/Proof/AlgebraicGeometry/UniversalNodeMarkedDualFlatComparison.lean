import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedDualFlatChange
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedIdealFlatChange
import Mathlib.LinearAlgebra.Dual.BaseChange

/-! Evaluation gives flat base change of the dual of the actual marked-node ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct WP.Geometry.NodeAlgebra
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance flatDualComparisonOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev I := MarkedNodeIdeal u v
private abbrev D := Module.Dual (A u v) (I u v)

variable (S : Type*) [CommRing S] [Algebra (A u v) S]

private abbrev J := extendedMarkedNodeIdeal u v S
private abbrev E := Module.Dual S (J u v S)
private abbrev coefficient := algebraMap (A u v) S

/-- The image of a section of the original marked ideal inside the actual extended ideal. -/
def extendedMarkedNodeIdealGenerator (z : I u v) : J u v S :=
  ⟨coefficient u v S z.val, Ideal.mem_map_of_mem (coefficient u v S) z.property⟩

private abbrev p := extendedMarkedNodeIdealGenerator u v S (firstMarkGenerator u v)
private abbrev q := extendedMarkedNodeIdealGenerator u v S (secondMarkGenerator u v)

private theorem extendedGeneratorPair_spans :
    J u v S = Ideal.span {(p u v S).val, (q u v S).val} := by
  have h : MarkedNodeIdeal u v = Ideal.span {firstMarkEquation u v, secondMarkEquation u v} := markIdeal_eq u v
  show (MarkedNodeIdeal u v).map (coefficient u v S) = _
  rw [h, Ideal.map_span, Set.image_pair]
  rfl

private theorem extendedEvaluation_mem (H : E u v S) :
    (H (p u v S), H (q u v S)) ∈ LinearMap.ker (markedNodeDualRelations u v S) := by
  let x : A u v := nodeQuotient u v (innerX B)
  let V : A u v := nodeQuotient u v (Polynomial.C (Polynomial.C v))
  have h₁ : coefficient u v S V • p u v S + coefficient u v S x • q u v S = 0 := by
    apply Subtype.ext
    change coefficient u v S V * coefficient u v S (firstMarkEquation u v) +
      coefficient u v S x * coefficient u v S (secondMarkEquation u v) = 0
    have h : V * firstMarkEquation u v + x * secondMarkEquation u v = 0 :=
      markEquation_relation_x u v
    rw [← map_mul, ← map_mul, ← map_add, h, map_zero]
  have h₂ : coefficient u v S (secondMarkEquation u v) • p u v S -
      coefficient u v S (firstMarkEquation u v) • q u v S = 0 := by
    apply Subtype.ext
    change coefficient u v S (secondMarkEquation u v) * coefficient u v S (firstMarkEquation u v) -
      coefficient u v S (firstMarkEquation u v) * coefficient u v S (secondMarkEquation u v) = 0
    ring
  apply LinearMap.mem_ker.mpr
  apply Prod.ext
  · simpa only [markedNodeDualRelations, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_zero, map_add, map_smul, smul_eq_mul, map_zero] using congrArg H h₁
  · simpa only [markedNodeDualRelations, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.snd_zero, map_sub, map_smul, smul_eq_mul, map_zero] using congrArg H h₂

private def extendedEvaluation : E u v S →ₗ[S] LinearMap.ker (markedNodeDualRelations u v S) where
  toFun H := ⟨(H (p u v S), H (q u v S)), extendedEvaluation_mem u v S H⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private theorem extendedEvaluation_injective : Function.Injective (extendedEvaluation u v S) := by
  intro F H e
  have h₁ : F (p u v S) = H (p u v S) :=
    congrArg (fun z : LinearMap.ker (markedNodeDualRelations u v S) => z.val.1) e
  have h₂ : F (q u v S) = H (q u v S) :=
    congrArg (fun z : LinearMap.ker (markedNodeDualRelations u v S) => z.val.2) e
  ext z
  have hz : z.val ∈ Ideal.span {(p u v S).val, (q u v S).val} := by
    rw [← extendedGeneratorPair_spans]
    exact z.property
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hz
  have hz' : a • p u v S + b • q u v S = z := Subtype.ext hab
  rw [← hz', map_add, map_add, map_smul, map_smul, map_smul, map_smul, h₁, h₂]

variable [Module.Flat (A u v) S]

private theorem idealExtension_symm_generator (z : I u v) :
    (markedNodeIdealFlatExtensionEquiv u v S).symm (extendedMarkedNodeIdealGenerator u v S z) =
      (1 : S) ⊗ₜ[A u v] z := by
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [markedNodeIdealFlatExtensionEquiv_tmul, mul_one]
  rfl

private def underlyingComparison : S ⊗[A u v] D u v →ₗ[S] E u v S :=
  ((Module.Dual.congr (markedNodeIdealFlatExtensionEquiv u v S)).toLinearMap.restrictScalars (A u v) ∘ₗ
    Module.Dual.baseChange S).liftBaseChange S

private theorem underlyingComparison_tmul (s : S) (F : D u v) (z : I u v) :
    underlyingComparison u v S (s ⊗ₜ[A u v] F) (extendedMarkedNodeIdealGenerator u v S z) =
      s * coefficient u v S (F z) := by
  rw [underlyingComparison, LinearMap.liftBaseChange_tmul]
  change s * Module.Dual.baseChange S F ((markedNodeIdealFlatExtensionEquiv u v S).symm
    (extendedMarkedNodeIdealGenerator u v S z)) = _
  rw [idealExtension_symm_generator, Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_one]

private theorem evaluation_comparison : (extendedEvaluation u v S).comp (underlyingComparison u v S) =
    (markedNodeDualFlatRelationEquiv u v S).toLinearMap := by
  apply AlgebraTensorModule.ext
  intro s F
  apply Subtype.ext
  rw [LinearEquiv.coe_coe, markedNodeDualFlatRelationEquiv_tmul]
  change (underlyingComparison u v S (s ⊗ₜ[A u v] F) (p u v S),
    underlyingComparison u v S (s ⊗ₜ[A u v] F) (q u v S)) = _
  rw [underlyingComparison_tmul, underlyingComparison_tmul, mul_comm s, mul_comm s]

/-- Formation of the actual marked-node ideal dual commutes with flat affine base change. -/
def markedNodeDualFlatExtensionEquiv : S ⊗[A u v] D u v ≃ₗ[S] E u v S :=
  LinearEquiv.ofBijective (underlyingComparison u v S) (by
    have h (z : S ⊗[A u v] D u v) :
        extendedEvaluation u v S (underlyingComparison u v S z) = markedNodeDualFlatRelationEquiv u v S z :=
      LinearMap.congr_fun (evaluation_comparison u v S) z
    constructor
    · intro z z' e
      apply (markedNodeDualFlatRelationEquiv u v S).injective
      rw [← h z, ← h z', e]
    · intro F
      obtain ⟨z, hz⟩ := (markedNodeDualFlatRelationEquiv u v S).surjective (extendedEvaluation u v S F)
      exact ⟨z, extendedEvaluation_injective u v S ((h z).trans hz)⟩)

/-- The flat comparison is the usual evaluation pairing on every original ideal section. -/
theorem markedNodeDualFlatExtensionEquiv_tmul (s : S) (F : D u v) (z : I u v) :
    markedNodeDualFlatExtensionEquiv u v S (s ⊗ₜ[A u v] F) (extendedMarkedNodeIdealGenerator u v S z) =
      s * coefficient u v S (F z) :=
  underlyingComparison_tmul u v S s F z

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
