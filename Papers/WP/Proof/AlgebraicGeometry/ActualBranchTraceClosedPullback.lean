import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceBasicMap
import Mathlib.RingTheory.PolynomialAlgebra

/-! Scheme pullback of a finite covering chart to the closed point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Polynomial TensorProduct AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

attribute [local instance] Polynomial.algebra Algebra.TensorProduct.rightAlgebra

variable {V k A U : Type} [CommRing V] [Field k] [CommRing A] [CommRing U]
    [Algebra V k] [Algebra V A] [Algebra V[X] A] [IsScalarTower V V[X] A]
    [Algebra k U] [Algebra k[X] U] [IsScalarTower k k[X] U]
    (p : V[X]) [IsLocalization.Away p A] [IsLocalization.Away (p.map (algebraMap V k)) U]

variable [Algebra A U]
    (he : ∀ b : V[X], algebraMap A U (algebraMap V[X] A b) =
      algebraMap k[X] U (b.map (algebraMap V k)))

include p he in
theorem closed_pullback {B : Type} [CommRing B] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] :
    IsPullback (Spec.algebraMap B (U ⊗[A] B)) (Spec.algebraMap k (U ⊗[A] B))
      (Spec.algebraMap V B) (Spec.algebraMap V k) := by
  have H : IsPullback (Spec.algebraMap B (U ⊗[A] B)) (Spec.algebraMap U (U ⊗[A] B))
      (Spec.algebraMap A B) (Spec.algebraMap A U) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A U B)).flip
  have ht := H.paste_vert (basic_pullback p he)
  have hb : Spec.algebraMap A B ≫ Spec.algebraMap V A = Spec.algebraMap V B := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq V A B).symm)
  have hu : Spec.algebraMap U (U ⊗[A] B) ≫ Spec.algebraMap k U =
      Spec.algebraMap k (U ⊗[A] B) := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (IsScalarTower.algebraMap_eq k U (U ⊗[A] B)).symm)
  rwa [hb,hu] at ht

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
