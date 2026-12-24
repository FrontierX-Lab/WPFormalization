import Papers.WP.Proof.AlgebraicGeometry.ActualSplitNodeNormalizationConductor
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Pi

/-! The normalized split node has one actual residue difference.
Its exact original branch sequence survives flat chart change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial TensorProduct
open WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite
open scoped TensorProduct nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

private local instance : Algebra (CoordinateRing K) K := (nodeResidue K).toRingHom.toAlgebra
private local instance : Algebra (CoordinateRing K) (BranchProduct K) := branchProductAlgebra K
private local instance (priority := 2000) : Module (CoordinateRing K) (BranchProduct K) :=
  Algebra.toModule

/-- Each original normalized branch evaluation is linear over the node
ring through the same original node-origin point. -/
def actualNodeNormalization_eval : Bool → BranchProduct K →ₐ[CoordinateRing K] K
  | false => {
      toRingHom := ((atOrigin K).comp (AlgHom.fst K K[X] K[X])).toRingHom
      commutes' := fun _ ↦ rfl }
  | true => {
      toRingHom := ((atOrigin K).comp (AlgHom.snd K K[X] K[X])).toRingHom
      commutes' := fun a ↦ (nodeResidue_eq_right K a).symm }

/-- The normalized branch residue difference as a map over the original
node coordinate ring. -/
def actualNodeNormalization_residueDifference : BranchProduct K →ₗ[CoordinateRing K] K :=
  (actualNodeNormalization_eval K false).toLinearMap -
    (actualNodeNormalization_eval K true).toLinearMap

/-- Gluing the actual split-node branches imposes precisely equality of
their two origin residues. -/
theorem actualNodeNormalization_residueDifference_exact :
    Function.Exact (algebraMap (CoordinateRing K) (BranchProduct K))
      (actualNodeNormalization_residueDifference K) := by
  intro b
  change atOrigin K b.1 - atOrigin K b.2 = 0 ↔ b ∈ Set.range (branchInclusion K)
  rw [sub_eq_zero]
  constructor
  · intro h
    exact ⟨(coordinateEquiv K).symm ⟨b, h⟩,
      congrArg Subtype.val ((coordinateEquiv K).apply_symm_apply ⟨b, h⟩)⟩
  · rintro ⟨a, rfl⟩
    exact (coordinateEquiv K a).property

/-- The actual normalized branch difference surjects onto the node
residue field. -/
theorem actualNodeNormalization_residueDifference_surjective :
    Function.Surjective (actualNodeNormalization_residueDifference K) := by
  intro c
  refine ⟨(C c, 0), ?_⟩
  change atOrigin K (C c) - atOrigin K 0 = c
  simp [atOrigin]

variable (T : Type) [CommRing T] [Algebra (CoordinateRing K) T]

/-- The two original branch-origin evaluations after the literal affine
scalar change are maps of actual tensor-product algebras. -/
def actualFlatNodeNormalization_eval (b : Bool) :
    (T ⊗[CoordinateRing K] BranchProduct K) →ₐ[T] T ⊗[CoordinateRing K] K :=
  Algebra.TensorProduct.map (AlgHom.id T T) (actualNodeNormalization_eval K b)

/-- The two original normalized branch residues after affine change of
the node chart give their difference over the original new ground. -/
def actualFlatNodeNormalization_residueDifference :
    (T ⊗[CoordinateRing K] BranchProduct K) →ₗ[T] T ⊗[CoordinateRing K] K :=
  (actualFlatNodeNormalization_eval K T false).toLinearMap -
    (actualFlatNodeNormalization_eval K T true).toLinearMap

private theorem lTensor_nodeResidueDifference :
    (actualNodeNormalization_residueDifference K).lTensor T =
      (actualFlatNodeNormalization_residueDifference K T).restrictScalars (CoordinateRing K) := by
  apply TensorProduct.ext'
  intro t b
  change (t ⊗ₜ[CoordinateRing K]
      (actualNodeNormalization_eval K false b - actualNodeNormalization_eval K true b)) =
    (t ⊗ₜ actualNodeNormalization_eval K false b) - (t ⊗ₜ actualNodeNormalization_eval K true b)
  exact TensorProduct.tmul_sub _ _ _

set_option maxHeartbeats 800000 in
-- Retain the old exact branch sequence under actual flat affine base change.
/-- On the actual affine flat chart the normalized branch elements come
from the original chart ring exactly when their origin residues match. -/
theorem actualFlatNodeNormalization_residueDifference_exact [Module.Flat (CoordinateRing K) T] :
    Function.Exact (algebraMap T (T ⊗[CoordinateRing K] BranchProduct K))
      (actualFlatNodeNormalization_residueDifference K T) := by
  let A := CoordinateRing K
  let B := BranchProduct K
  let i := Algebra.linearMap A B
  let e := Algebra.TensorProduct.rid A A T
  have hEx : Function.Exact (i.lTensor T)
      ((actualNodeNormalization_residueDifference K).lTensor T) :=
    Module.Flat.lTensor_exact T (actualNodeNormalization_residueDifference_exact K)
  have hComp (x : T ⊗[A] A) : (algebraMap T (T ⊗[A] B)) (e x) = i.lTensor T x :=
    congrArg (fun f : (T ⊗[A] A) →ₗ[A] T ⊗[A] B => f x)
      (Algebra.TensorProduct.linearMap_comp_rid (B := B) A T)
  intro x
  have hx := hEx x
  rw [lTensor_nodeResidueDifference] at hx
  change (actualFlatNodeNormalization_residueDifference K T) x = 0 ↔ _ at hx
  rw [hx]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨e a, (hComp a).trans ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨e.symm a, (hComp (e.symm a)).symm.trans (by simpa only [e.apply_symm_apply] using ha)⟩

private theorem actualFlatNodeNormalization_eval_tmul (b : Bool) (t : T) (r : BranchProduct K) :
    actualFlatNodeNormalization_eval K T b (t ⊗ₜ r) =
      t ⊗ₜ actualNodeNormalization_eval K b r := rfl

set_option maxHeartbeats 950000 in
-- Test the defining conductor condition on each of the two literal branch idempotents.
/-- After any actual flat affine scalar change of the node, the
normalized conductor cuts out both original branch origins. -/
theorem actualFlatNodeNormalization_conductor_eq_branchOrigins [Module.Flat (CoordinateRing K) T] :
    conductor T (0 : T ⊗[CoordinateRing K] BranchProduct K) =
      RingHom.ker ((actualFlatNodeNormalization_eval K T false).prod
        (actualFlatNodeNormalization_eval K T true)).toRingHom := by
  let A := CoordinateRing K
  let B := BranchProduct K
  let F := actualFlatNodeNormalization_eval K T false
  let G := actualFlatNodeNormalization_eval K T true
  ext x
  rw [mem_conductor_iff, Algebra.adjoin_singleton_zero, RingHom.mem_ker]
  have hMem (b : T ⊗[A] B) : b ∈ (⊥ : Subalgebra T (T ⊗[A] B)) ↔ F b = G b := by
    rw [Algebra.mem_bot]
    exact ((actualFlatNodeNormalization_residueDifference_exact K T b).symm.trans sub_eq_zero)
  change (∀ b : T ⊗[A] B, x * b ∈ (⊥ : Subalgebra T (T ⊗[A] B))) ↔
    (F x, G x) = (0, 0)
  simp only [hMem, Prod.mk_inj]
  constructor
  · intro h
    let l : T ⊗[A] B := (1 : T) ⊗ₜ (1, 0)
    let r : T ⊗[A] B := (1 : T) ⊗ₜ (0, 1)
    have hl₁ : F l = 1 := by
      change actualFlatNodeNormalization_eval K T false ((1 : T) ⊗ₜ (1, 0)) = _
      rw [actualFlatNodeNormalization_eval_tmul]
      change (1 : T) ⊗ₜ[CoordinateRing K] atOrigin K 1 = _
      rw [map_one, ← Algebra.TensorProduct.one_def]
    have hl₂ : G l = 0 := by
      change actualFlatNodeNormalization_eval K T true ((1 : T) ⊗ₜ (1, 0)) = _
      rw [actualFlatNodeNormalization_eval_tmul]
      change (1 : T) ⊗ₜ[CoordinateRing K] atOrigin K 0 = _
      rw [map_zero, tmul_zero]
    have hr₁ : F r = 0 := by
      change actualFlatNodeNormalization_eval K T false ((1 : T) ⊗ₜ (0, 1)) = _
      rw [actualFlatNodeNormalization_eval_tmul]
      change (1 : T) ⊗ₜ[CoordinateRing K] atOrigin K 0 = _
      rw [map_zero, tmul_zero]
    have hr₂ : G r = 1 := by
      change actualFlatNodeNormalization_eval K T true ((1 : T) ⊗ₜ (0, 1)) = _
      rw [actualFlatNodeNormalization_eval_tmul]
      change (1 : T) ⊗ₜ[CoordinateRing K] atOrigin K 1 = _
      rw [map_one, ← Algebra.TensorProduct.one_def]
    exact ⟨by simpa only [map_mul, hl₁, hl₂, mul_one, mul_zero] using h l,
      by simpa only [map_mul, hr₁, hr₂, mul_one, mul_zero] using (h r).symm⟩
  · rintro ⟨hF, hG⟩ b
    rw [map_mul, map_mul, hF, hG, zero_mul, zero_mul]

private theorem flatGenerator_multiplication :
    (Algebra.lmul (CoordinateRing K) (BranchProduct K) (X, X)).lTensor T =
      (Algebra.lmul T (T ⊗[CoordinateRing K] BranchProduct K)
        ((1 : T) ⊗ₜ (X, X))).restrictScalars (CoordinateRing K) := by
  apply TensorProduct.ext'
  intro t b
  change (t ⊗ₜ[CoordinateRing K] (((X, X) : BranchProduct K) * b)) =
    ((1 : T) ⊗ₜ (X, X)) * (t ⊗ₜ b)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

set_option maxHeartbeats 1300000 in
-- Exactness of multiplication followed by the branch residues is retained by flatness.
/-- The original normalized branch-origin conductor after actual flat
affine change is the principal ideal generated by the scalar extension
of the original pair of branch coordinates. -/
theorem actualFlatNodeNormalization_conductor_eq_principal [Module.Flat (CoordinateRing K) T] :
    conductor T (0 : T ⊗[CoordinateRing K] BranchProduct K) =
      Ideal.span ({((1 : T) ⊗ₜ (X, X))} : Set (T ⊗[CoordinateRing K] BranchProduct K)) := by
  let A := CoordinateRing K
  let B := BranchProduct K
  let μ := Algebra.lmul A B (X, X)
  let β := (actualNodeNormalization_eval K false).prod (actualNodeNormalization_eval K true)
  let ρ := (actualFlatNodeNormalization_eval K T false).prod
    (actualFlatNodeNormalization_eval K T true)
  let e := Algebra.TensorProduct.prodRight A T T K K
  have hEx : Function.Exact μ β.toLinearMap := by
    intro b
    change β b = 0 ↔ ∃ c : B, ((X, X) : B) * c = b
    rw [← RingHom.mem_ker]
    change b ∈ RingHom.ker (actualNodeNormalizedBranchOrigins K).toRingHom ↔ _
    rw [← actualNodeNormalization_conductor_eq_branchOrigins,
      actualNodeNormalization_conductor_eq_principal, Ideal.mem_span_singleton]
    exact exists_congr (fun _ ↦ eq_comm)
  have hFlat := Module.Flat.lTensor_exact T hEx
  have hρ : (e.toLinearMap.restrictScalars A).comp (β.toLinearMap.lTensor T) =
      ρ.toLinearMap.restrictScalars A := by
    apply TensorProduct.ext'
    intro t b
    rfl
  rw [actualFlatNodeNormalization_conductor_eq_branchOrigins]
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change ρ x = 0 ↔ _
  have hx : e (β.toLinearMap.lTensor T x) = ρ x :=
    congrArg (fun m : (T ⊗[A] B) →ₗ[A] _ ↦ m x) hρ
  rw [← hx, ← map_zero e, e.injective.eq_iff, hFlat x, flatGenerator_multiplication]
  exact exists_congr (fun _ ↦ eq_comm)

set_option maxHeartbeats 900000 in
-- Flatness preserves injectivity of multiplication by the original normalized coordinates.
/-- The normalized conductor generator after actual flat affine scalar
change is a non-zero-divisor. -/
theorem actualFlatNodeNormalization_conductor_generator_isRegular
    [Module.Flat (CoordinateRing K) T] :
    ((1 : T) ⊗ₜ (X, X) : T ⊗[CoordinateRing K] BranchProduct K) ∈
      (T ⊗[CoordinateRing K] BranchProduct K)⁰ := by
  let μ := Algebra.lmul (CoordinateRing K) (BranchProduct K) (X, X)
  have hInj : Function.Injective μ :=
    (isRegular_iff_mem_nonZeroDivisors.mpr
      (actualNodeNormalization_conductor_generator_isRegular K)).left
  have hFlat := Module.Flat.lTensor_preserves_injective_linearMap (M := T) μ hInj
  rw [flatGenerator_multiplication] at hFlat
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  exact hFlat (hx.trans (mul_zero _).symm)

end WP.AlgebraicGeometry.MarkedCurves
