import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceGenericNode
import Mathlib.RingTheory.Unramified.Finite

/-! The trace of an endomorphism averaged over a formally unramified algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    (φ : B →ₗ[A] B)

def average : B ⊗[A] B →ₗ[A] B :=
  (Algebra.TensorProduct.lmul' A).toLinearMap.comp (φ.lTensor B)

theorem average_tmul (x y : B) : average φ (x ⊗ₜ[A] y) = x * φ y := rfl

theorem average_left (x : B) (z : B ⊗[A] B) :
    average φ ((x ⊗ₜ[A] (1 : B)) * z) = x * average φ z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hu hv => rw [mul_add,map_add,map_add,hu,hv,mul_add]
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,average_tmul,average_tmul,mul_assoc]

def acting (z : B ⊗[A] B) : B →ₗ[A] B :=
  (average φ).comp ((LinearMap.mulLeft A z).comp
    (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).toLinearMap)

theorem acting_apply (z : B ⊗[A] B) (x : B) :
    acting φ z x = average φ (z * ((1 : B) ⊗ₜ[A] x)) := rfl

variable (R) [Module.Finite R B] [Free R B]

theorem trace_acting (z : B ⊗[A] B) :
    LinearMap.trace R B ((acting φ z).restrictScalars R) =
      LinearMap.trace R B ((φ.restrictScalars R).comp
        (LinearMap.mulLeft R (Algebra.TensorProduct.lmul' A z))) := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv =>
    have hu' : (acting φ (u + v)).restrictScalars R =
        (acting φ u).restrictScalars R + (acting φ v).restrictScalars R := by
      ext x
      change average φ ((u + v) * _) = average φ _ + average φ _
      rw [add_mul,map_add]
      rfl
    have hv' : LinearMap.mulLeft R (Algebra.TensorProduct.lmul' A (u + v)) =
        LinearMap.mulLeft R (Algebra.TensorProduct.lmul' A u) +
        LinearMap.mulLeft R (Algebra.TensorProduct.lmul' A v) := by
      ext x
      rw [map_add,LinearMap.add_apply,LinearMap.mulLeft_apply,add_mul]
      rfl
    rw [hu',map_add,hu,hv,hv',LinearMap.comp_add,map_add]
  | tmul a b =>
    let f := (φ.restrictScalars R).comp (LinearMap.mulLeft R b)
    let g := LinearMap.mulLeft R a
    have he : (acting φ (a ⊗ₜ[A] b)).restrictScalars R = g.comp f := by
      ext x
      change average φ ((a ⊗ₜ[A] b) * ((1 : B) ⊗ₜ[A] x)) = a * φ (b * x)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, average_tmul]
    rw [he,LinearMap.trace_comp_comm',Algebra.TensorProduct.lmul'_apply_tmul]
    apply congrArg (LinearMap.trace R B)
    ext x
    change φ (b * (a * x)) = φ (a * b * x)
    rw [← mul_assoc,mul_comm b]

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
