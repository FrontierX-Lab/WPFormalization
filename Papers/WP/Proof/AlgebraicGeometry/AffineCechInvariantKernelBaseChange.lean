import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.Maps

/-! The literal unit equation on affine pair overlaps commutes with flat
affine base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open TensorProduct Algebra.TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

private abbrev left (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B →ₐ[A] B ⊗[A] B :=
  Algebra.TensorProduct.includeLeft (R := A) (S := A)
private abbrev right (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B →ₐ[A] B ⊗[A] B :=
  Algebra.TensorProduct.includeRight (R := A)

/-- A section of the original cover descends exactly when the twisted
two actual projections agree in the pair overlap. -/
def affineCechInvariantDifference (u : (B ⊗[A] B)ˣ) : B →ₗ[A] B ⊗[A] B :=
  (LinearMap.mulRight A (u : B ⊗[A] B)).comp (left A B).toLinearMap - (right A B).toLinearMap

/-- The defining pair relation on an actual section. -/
theorem affineCechInvariantDifference_apply (u : (B ⊗[A] B)ˣ) (b : B) :
    affineCechInvariantDifference u b = left A B b * (u : B ⊗[A] B) - right A B b := rfl

variable (A B) (T : Type) [CommRing T] [Algebra A T]

private abbrev step : B →ₐ[A] T ⊗[A] B := Algebra.TensorProduct.includeRight (R := A)

/-- The actual two projection maps base change to the affine pair of
the tensor-extended cover. -/
def affineCechPairBaseChange :
    B ⊗[A] B →ₐ[A] (T ⊗[A] B) ⊗[T] (T ⊗[A] B) :=
  Algebra.TensorProduct.lift ((left T (T ⊗[A] B)).restrictScalars A |>.comp (step A B T))
    ((right T (T ⊗[A] B)).restrictScalars A |>.comp (step A B T)) fun _ _ => Commute.all _ _

private theorem pairBaseChange_left (b : B) :
    affineCechPairBaseChange A B T (left A B b) = left T (T ⊗[A] B) (step A B T b) := by
  simp [affineCechPairBaseChange, Algebra.TensorProduct.one_def]

private theorem pairBaseChange_right (b : B) :
    affineCechPairBaseChange A B T (right A B b) = right T (T ⊗[A] B) (step A B T b) := by
  simp [affineCechPairBaseChange, Algebra.TensorProduct.one_def]

private theorem pairBaseChange_distrib_tmul (t : T) (v : B ⊗[A] B) :
    TensorProduct.AlgebraTensorModule.distribBaseChange A T B B (t ⊗ₜ[A] v) =
      t • affineCechPairBaseChange A B T v := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
    simp [affineCechPairBaseChange, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul', Algebra.smul_def]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy, smul_add]

variable {A B}

/-- The exact twisted two-map equation is preserved under affine scalar extension. -/
theorem affineCechInvariantDifference_baseChange (u : (B ⊗[A] B)ˣ) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange A T B B).toLinearMap.comp
        (TensorProduct.AlgebraTensorModule.lTensor T T (affineCechInvariantDifference u)) =
      affineCechInvariantDifference (Units.map (affineCechPairBaseChange A B T).toMonoidHom u) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro t b
  change TensorProduct.AlgebraTensorModule.distribBaseChange A T B B
       (t ⊗ₜ[A] affineCechInvariantDifference u b) =
    affineCechInvariantDifference (Units.map (affineCechPairBaseChange A B T).toMonoidHom u) (t ⊗ₜ[A] b)
  rw [pairBaseChange_distrib_tmul, affineCechInvariantDifference_apply,
    affineCechInvariantDifference_apply, map_sub, map_mul, pairBaseChange_left, pairBaseChange_right, smul_sub]
  change t • (left T (T ⊗[A] B) (step A B T b) * affineCechPairBaseChange A B T (u : B ⊗[A] B)) -
      t • right T (T ⊗[A] B) (step A B T b) = _
  have ht : t • step A B T b = t ⊗ₜ[A] b := by simp [step, TensorProduct.smul_tmul']
  have hl : t • left T (T ⊗[A] B) (step A B T b) = left T (T ⊗[A] B) (t ⊗ₜ[A] b) :=
    (((left T (T ⊗[A] B)).toLinearMap).map_smul t (step A B T b)).symm.trans (congrArg _ ht)
  have hr : t • right T (T ⊗[A] B) (step A B T b) = right T (T ⊗[A] B) (t ⊗ₜ[A] b) :=
    (((right T (T ⊗[A] B)).toLinearMap).map_smul t (step A B T b)).symm.trans (congrArg _ ht)
  rw [← smul_mul_assoc, hl, hr]
  rfl

/-- Flat base change preserves the actual invariant sections of the
transition unit on the original affine cover. -/
def affineCechInvariantKernel_flatChange [Module.Flat A T] (u : (B ⊗[A] B)ˣ) :
    T ⊗[A] LinearMap.ker (affineCechInvariantDifference u) ≃ₗ[T]
      LinearMap.ker (affineCechInvariantDifference (Units.map (affineCechPairBaseChange A B T).toMonoidHom u)) := by
  let f := TensorProduct.AlgebraTensorModule.lTensor T T (affineCechInvariantDifference u)
  have hker : LinearMap.ker f =
      LinearMap.ker (affineCechInvariantDifference (Units.map (affineCechPairBaseChange A B T).toMonoidHom u)) := by
    rw [← affineCechInvariantDifference_baseChange]
    ext x
    simp [f]
  exact LinearMap.tensorKerEquiv T T (affineCechInvariantDifference u) ≪≫ₗ LinearEquiv.ofEq _ _ hker

end WP.AlgebraicGeometry
