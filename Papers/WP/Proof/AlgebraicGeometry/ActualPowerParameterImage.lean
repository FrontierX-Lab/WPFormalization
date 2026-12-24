import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Maps

/-! The scheme-theoretic image of two systems of affine coordinates
on the same family of tests. The tests detect identities over the
image algebra, including nilpotent identities. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct
open Algebra.TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

universe u

variable {R A B : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (X : ∀ (T : Type) [CommRing T] [Algebra R T], Type u)
    (a : ∀ (T : Type) [CommRing T] [Algebra R T], X T → (A →ₐ[R] T))
    (b : ∀ (T : Type) [CommRing T] [Algebra R T], X T → (B →ₐ[R] T))

private def equations : Ideal (A ⊗[R] B) where
  carrier := {z | ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
    productMap (a T x) (b T x) z = 0}
  zero_mem' := fun _ _ _ _ => map_zero _
  add_mem' := by
    intro p q hp hq T _ _ x
    rw [map_add, hp T x, hq T x, add_zero]
  smul_mem' := by
    intro p q hq T _ _ x
    rw [smul_eq_mul, map_mul, hq T x, mul_zero]

/-- Coordinate algebra retaining exactly the identities on all tests. -/
abbrev actualPowerParameterImage := (A ⊗[R] B) ⧸ equations X a b

private abbrev q := Ideal.Quotient.mkₐ R (equations X a b)

/-- Read both sets of coordinates at the same point. -/
def actualPowerParameterImagePoint (T : Type) [CommRing T] [Algebra R T] (x : X T) :
    actualPowerParameterImage X a b →ₐ[R] T :=
  Ideal.Quotient.liftₐ _ (productMap (a T x) (b T x)) (fun _ h => h T x)

/-- The two original assignments are recovered by the two projections. -/
theorem actualPowerParameterImage_projections :
    ∃ (f : A →ₐ[R] actualPowerParameterImage X a b) (g : B →ₐ[R] actualPowerParameterImage X a b),
      ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
        (actualPowerParameterImagePoint X a b T x).comp f = a T x ∧
        (actualPowerParameterImagePoint X a b T x).comp g = b T x := by
  refine ⟨(q X a b).comp includeLeft, (q X a b).comp includeRight, ?_⟩
  intro T _ _ x
  exact ⟨productMap_left _ _, productMap_right _ _⟩

/-- The family of points is jointly faithful on the image algebra. -/
theorem actualPowerParameterImage_zero (z : actualPowerParameterImage X a b)
    (h : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      actualPowerParameterImagePoint X a b T x z = 0) : z = 0 := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

/-- The image reads naturally whenever both original coordinates do. -/
theorem actualPowerParameterImage_natural {T U : Type} [CommRing T] [CommRing U]
    [Algebra R T] [Algebra R U] (f : T →ₐ[R] U) (x : X T) (y : X U)
    (ha : a U y = f.comp (a T x)) (hb : b U y = f.comp (b T x)) :
    actualPowerParameterImagePoint X a b U y =
      f.comp (actualPowerParameterImagePoint X a b T x) := by
  apply Ideal.Quotient.algHom_ext R
  apply Algebra.TensorProduct.ext'
  intro v w
  change a U y v * b U y w = f (a T x v * b T x w)
  rw [ha, hb, map_mul]
  rfl

/-- The image is affine of finite type, even for an unbounded family of tests. -/
theorem actualPowerParameterImage_finiteType [ha : Algebra.FiniteType R A]
    [Algebra.FiniteType R B] : Algebra.FiniteType R (actualPowerParameterImage X a b) := by
  let : Algebra.FiniteType R (A ⊗[R] B) := Algebra.FiniteType.trans ha inferInstance
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
