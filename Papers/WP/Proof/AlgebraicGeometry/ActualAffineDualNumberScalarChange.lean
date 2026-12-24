import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.TensorProduct.Maps

/-! Scalar extension by the dual numbers is the dual-number algebra of the
original affine coordinate ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra.TensorProduct TrivSqZeroExt
open scoped TensorProduct DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K A : Type) [CommRing K] [CommRing A] [Algebra K A]

private def baseDualNumbers : K[ε] →ₐ[K] A[ε] :=
  DualNumber.lift
    ⟨(Algebra.ofId K A[ε], ε), DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩

private def toDualNumbers : (A ⊗[K] K[ε]) →ₐ[A] A[ε] :=
  Algebra.TensorProduct.productLeftAlgHom (inlAlgHom A A A) (baseDualNumbers K A)

private def fromDualNumbers : A[ε] →ₐ[A] (A ⊗[K] K[ε]) :=
  DualNumber.lift
    ⟨(Algebra.ofId A (A ⊗[K] K[ε]), (1 : A) ⊗ₜ[K] (ε : K[ε])),
      by rw [tmul_mul_tmul, DualNumber.eps_mul_eps, TensorProduct.tmul_zero],
      fun _ => Commute.all _ _⟩

private theorem toDualNumbers_left (a : A) :
    toDualNumbers K A (a ⊗ₜ[K] (1 : K[ε])) = inl a := by
  calc
    _ = (inlAlgHom A A A) a := by simp only [toDualNumbers, lift_tmul, map_one, mul_one]
    _ = inl a := rfl

private theorem toDualNumbers_eps :
    toDualNumbers K A ((1 : A) ⊗ₜ[K] (ε : K[ε])) = ε := by
  simp only [toDualNumbers, lift_tmul, map_one, one_mul, baseDualNumbers,
    DualNumber.lift_apply_eps]

private theorem fromDualNumbers_eps :
    fromDualNumbers K A (ε : A[ε]) = (1 : A) ⊗ₜ[K] (ε : K[ε]) := by
  rw [fromDualNumbers, DualNumber.lift_apply_eps]

/-- On the actual affine pullback over the dual-number base, the tensor
algebra is the original coordinate ring with the same square-zero variable. -/
def actualTensorDualNumberAlgEquiv : A ⊗[K] K[ε] ≃ₐ[A] A[ε] :=
  AlgEquiv.ofAlgHom (toDualNumbers K A) (fromDualNumbers K A) (by
    apply DualNumber.algHom_ext
    change toDualNumbers K A (fromDualNumbers K A ε) = ε
    rw [fromDualNumbers_eps, toDualNumbers_eps]) (by
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · apply DualNumber.algHom_ext
      change fromDualNumbers K A (toDualNumbers K A ((1 : A) ⊗ₜ[K] (ε : K[ε]))) =
        (1 : A) ⊗ₜ[K] (ε : K[ε])
      rw [toDualNumbers_eps, fromDualNumbers_eps])

@[simp] theorem actualTensorDualNumberAlgEquiv_left (a : A) :
    actualTensorDualNumberAlgEquiv K A (a ⊗ₜ[K] (1 : K[ε])) = inl a :=
  toDualNumbers_left K A a

@[simp] theorem actualTensorDualNumberAlgEquiv_eps :
    actualTensorDualNumberAlgEquiv K A ((1 : A) ⊗ₜ[K] (ε : K[ε])) = ε :=
  toDualNumbers_eps K A

/-- Reduction to the original affine ring is the base map that kills ε. -/
theorem actualTensorDualNumberAlgEquiv_reduction :
    (fstHom A A A).comp (actualTensorDualNumberAlgEquiv K A).toAlgHom =
      Algebra.TensorProduct.productLeftAlgHom (AlgHom.id A A)
        ((Algebra.ofId K A).comp (fstHom K K K)) := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply DualNumber.algHom_ext
    let ρ := (Algebra.ofId K A).comp (fstHom K K K)
    change (actualTensorDualNumberAlgEquiv K A ((1 : A) ⊗ₜ[K] (ε : K[ε]))).fst =
      Algebra.TensorProduct.productLeftAlgHom (AlgHom.id A A) ρ ((1 : A) ⊗ₜ[K] (ε : K[ε]))
    have hρ : ρ (ε : K[ε]) = 0 := by
      change algebraMap K A ((ε : K[ε]).fst) = 0
      rw [DualNumber.fst_eps, map_zero]
    rw [actualTensorDualNumberAlgEquiv_eps, DualNumber.fst_eps, lift_tmul, hρ, mul_zero]

variable {K A} {B : Type} [CommRing B] [Algebra K B]

/-- The actual affine restriction on the dual-number algebra acts on each
original coefficient and carries ε to ε. -/
def actualDualNumberCoefficientMap (f : A →ₐ[K] B) : A[ε] →ₐ[K] B[ε] :=
  DualNumber.lift
    ⟨((inlAlgHom K B B).comp f, ε), DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩

/-- The affine dual-number comparison is natural for every original algebra map. -/
theorem actualTensorDualNumberAlgEquiv_naturality (f : A →ₐ[K] B) :
    (actualDualNumberCoefficientMap f).comp
      ((actualTensorDualNumberAlgEquiv K A).toAlgHom.restrictScalars K) =
    ((actualTensorDualNumberAlgEquiv K B).toAlgHom.restrictScalars K).comp
      (Algebra.TensorProduct.map f (AlgHom.id K K[ε])) := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro a
    change actualDualNumberCoefficientMap f
      (actualTensorDualNumberAlgEquiv K A (a ⊗ₜ[K] (1 : K[ε]))) =
      actualTensorDualNumberAlgEquiv K B
        (Algebra.TensorProduct.map f (AlgHom.id K K[ε]) (a ⊗ₜ[K] (1 : K[ε])))
    have hc : actualDualNumberCoefficientMap f (inl a) = inl (f a) :=
      DualNumber.lift_apply_inl _ a
    simpa only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      actualTensorDualNumberAlgEquiv_left] using hc
  · apply DualNumber.algHom_ext
    change actualDualNumberCoefficientMap f
      (actualTensorDualNumberAlgEquiv K A ((1 : A) ⊗ₜ[K] (ε : K[ε]))) =
      actualTensorDualNumberAlgEquiv K B
        (Algebra.TensorProduct.map f (AlgHom.id K K[ε]) ((1 : A) ⊗ₜ[K] (ε : K[ε])))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
      actualTensorDualNumberAlgEquiv_eps, actualTensorDualNumberAlgEquiv_eps,
      actualDualNumberCoefficientMap, DualNumber.lift_apply_eps]

end WP.AlgebraicGeometry.MarkedCurves
