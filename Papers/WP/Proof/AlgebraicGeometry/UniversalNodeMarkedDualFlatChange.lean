import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeDualModule
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! Flat coefficient change of the exact relation module of the actual marked-node ideal dual. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct WP.Geometry.NodeAlgebra
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance flatDualOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev D := MarkedNodeIdeal u v →ₗ[A u v] A u v
private abbrev x : A u v := nodeQuotient u v (innerX B)
private abbrev V : A u v := nodeQuotient u v (Polynomial.C (Polynomial.C v))

variable (S : Type*) [CommRing S] [Algebra (A u v) S]

/-- The two original marked-ideal relation equations on a pair of coefficient values. -/
def markedNodeDualRelations : S × S →ₗ[S] S × S where
  toFun p := (algebraMap (A u v) S (V u v) * p.1 + algebraMap (A u v) S (x u v) * p.2,
    algebraMap (A u v) S (secondMarkEquation u v) * p.1 - algebraMap (A u v) S (firstMarkEquation u v) * p.2)
  map_add' p q := by apply Prod.ext <;> dsimp <;> ring
  map_smul' r p := by apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

private theorem evaluationPair_mem (F : D u v) :
    (F (firstMarkGenerator u v), F (secondMarkGenerator u v)) ∈ LinearMap.ker (markedNodeDualRelations u v (A u v)) := by
  have h₁ : V u v • firstMarkGenerator u v + x u v • secondMarkGenerator u v = 0 :=
    Subtype.ext (markEquation_relation_x u v)
  have h₂ : secondMarkEquation u v • firstMarkGenerator u v -
      firstMarkEquation u v • secondMarkGenerator u v = 0 := by
    apply Subtype.ext
    change secondMarkEquation u v * firstMarkEquation u v - firstMarkEquation u v * secondMarkEquation u v = 0
    ring
  apply LinearMap.mem_ker.mpr
  apply Prod.ext
  · simpa only [markedNodeDualRelations, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_zero, Algebra.algebraMap_self, RingHom.id_apply, map_add, map_smul, smul_eq_mul, map_zero]
      using congrArg F h₁
  · simpa only [markedNodeDualRelations, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.snd_zero, Algebra.algebraMap_self, RingHom.id_apply, map_sub, map_smul, smul_eq_mul, map_zero]
      using congrArg F h₂

private def dualToKernel : D u v →ₗ[A u v] LinearMap.ker (markedNodeDualRelations u v (A u v)) where
  toFun F := ⟨(F (firstMarkGenerator u v), F (secondMarkGenerator u v)), evaluationPair_mem u v F⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- The actual dual is the kernel of its two original generator relations. -/
def markedNodeDualRelationEquiv : D u v ≃ₗ[A u v] LinearMap.ker (markedNodeDualRelations u v (A u v)) :=
  LinearEquiv.ofBijective (dualToKernel u v) (by
    constructor
    · intro F H e
      apply markedNodeDual_ext u v F H
      · exact congrArg (fun z : LinearMap.ker (markedNodeDualRelations u v (A u v)) => z.val.1) e
      · exact congrArg (fun z : LinearMap.ker (markedNodeDualRelations u v (A u v)) => z.val.2) e
    · intro p
      have h := LinearMap.mem_ker.mp p.property
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      obtain ⟨F, ⟨ha, hb⟩, _⟩ := markedNodeIdealDual_exists_unique u v p.val.1 p.val.2 h₁ h₂
      exact ⟨F, Subtype.ext (Prod.ext ha hb)⟩)

private def pairTensorEquiv : S ⊗[A u v] (A u v × A u v) ≃ₗ[S] S × S :=
  (TensorProduct.prodRight (A u v) S S (A u v) (A u v)).trans
    (LinearEquiv.prodCongr (AlgebraTensorModule.rid (A u v) S S) (AlgebraTensorModule.rid (A u v) S S))

private theorem pairTensorEquiv_tmul (r : S) (p : A u v × A u v) :
    pairTensorEquiv u v S (r ⊗ₜ[A u v] p) =
      (algebraMap (A u v) S p.1 * r, algebraMap (A u v) S p.2 * r) := by
  change (p.1 • r, p.2 • r) = _
  rw [Algebra.smul_def, Algebra.smul_def]

private theorem pairTensorEquiv_commutes :
    (markedNodeDualRelations u v S).comp (pairTensorEquiv u v S).toLinearMap =
      (pairTensorEquiv u v S).toLinearMap.comp (AlgebraTensorModule.lTensor S S (markedNodeDualRelations u v (A u v))) := by
  apply AlgebraTensorModule.ext
  intro r p
  change markedNodeDualRelations u v S (pairTensorEquiv u v S (r ⊗ₜ[A u v] p)) =
    pairTensorEquiv u v S (r ⊗ₜ[A u v] markedNodeDualRelations u v (A u v) p)
  rw [pairTensorEquiv_tmul, pairTensorEquiv_tmul]
  apply Prod.ext <;> simp only [markedNodeDualRelations, LinearMap.coe_mk, AddHom.coe_mk,
    Algebra.algebraMap_self, RingHom.id_apply, map_add, map_sub, map_mul] <;> ring

private def tensorRelationKernelEquiv :
    LinearMap.ker (AlgebraTensorModule.lTensor S S (markedNodeDualRelations u v (A u v))) ≃ₗ[S]
      LinearMap.ker (markedNodeDualRelations u v S) where
  toFun z := ⟨pairTensorEquiv u v S z.val, by
    apply LinearMap.mem_ker.mpr
    change ((markedNodeDualRelations u v S).comp (pairTensorEquiv u v S).toLinearMap) z.val = 0
    rw [pairTensorEquiv_commutes, LinearMap.comp_apply, LinearMap.mem_ker.mp z.property, map_zero]⟩
  invFun z := ⟨(pairTensorEquiv u v S).symm z.val, by
    apply LinearMap.mem_ker.mpr
    apply (pairTensorEquiv u v S).injective
    change ((pairTensorEquiv u v S).toLinearMap.comp
      (AlgebraTensorModule.lTensor S S (markedNodeDualRelations u v (A u v))))
        ((pairTensorEquiv u v S).symm z.val) = pairTensorEquiv u v S 0
    rw [← pairTensorEquiv_commutes, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp z.property, map_zero]⟩
  left_inv z := Subtype.ext ((pairTensorEquiv u v S).symm_apply_apply z.val)
  right_inv z := Subtype.ext ((pairTensorEquiv u v S).apply_symm_apply z.val)
  map_add' p q := Subtype.ext (map_add (pairTensorEquiv u v S) p.val q.val)
  map_smul' r p := Subtype.ext (map_smul (pairTensorEquiv u v S) r p.val)

/-- Flat base change of the actual dual is exactly the module of the two changed relations. -/
def markedNodeDualFlatRelationEquiv [Module.Flat (A u v) S] :
    S ⊗[A u v] D u v ≃ₗ[S] LinearMap.ker (markedNodeDualRelations u v S) :=
  (AlgebraTensorModule.congr (LinearEquiv.refl S S) (markedNodeDualRelationEquiv u v)).trans
    ((LinearMap.tensorKerEquiv S S (markedNodeDualRelations u v (A u v))).trans (tensorRelationKernelEquiv u v S))

/-- On pure tensors the changed relation pair evaluates the two original marked generators. -/
theorem markedNodeDualFlatRelationEquiv_tmul [Module.Flat (A u v) S] (s : S) (F : D u v) :
    (markedNodeDualFlatRelationEquiv u v S (s ⊗ₜ[A u v] F)).val =
      (algebraMap (A u v) S (F (firstMarkGenerator u v)) * s,
        algebraMap (A u v) S (F (secondMarkGenerator u v)) * s) := by
  change pairTensorEquiv u v S ((LinearMap.tensorKerEquiv S S
    (markedNodeDualRelations u v (A u v))
    ((AlgebraTensorModule.congr (LinearEquiv.refl S S) (markedNodeDualRelationEquiv u v))
      (s ⊗ₜ[A u v] F))).val) = _
  rw [AlgebraTensorModule.congr_tmul, LinearMap.tensorKerEquiv_apply,
    LinearMap.tensorKer_tmul, pairTensorEquiv_tmul]
  rfl

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
