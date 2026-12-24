import Papers.WP.Proof.AlgebraicGeometry.ActualValuationAtlasDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineClosedImmersionModuleSections
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionModuleMapGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshPole

/-! The differential of the section ideal generates the restricted canonical line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
open WP.AlgebraicGeometry.UniversalSmoothing
open TensorProduct KaehlerDifferential Opposite
open scoped TensorProduct

namespace Adjunction

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]

theorem fundamental_surjective (L : ActualRelativeAffineCanonicalLine R A)
    [Algebra.FormallySmooth R A] : Function.Surjective L.fundamental := by
  cases L with
  | smooth _ => exact Function.surjective_id
  | @nodal C E _ _ _ _ _ _ _ c =>
    exact (actualEtaleNodeAdjunctionFundamental_smoothIso (A := A) c).surjective

variable [Algebra R B] [Algebra A B] [IsScalarTower R A B]

theorem from_ideal [Algebra.FormallyUnramified R B]
    (hs : Function.Surjective (algebraMap A B)) (M : Type) [AddCommGroup M] [Module A M]
    (u : Ω[A⁄R] →ₗ[A] M) (hu : Function.Surjective u) (m : M) :
    ∃ a : A, algebraMap A B a = 0 ∧ (1 : B) ⊗ₜ[A] u (D R A a) = (1 : B) ⊗ₜ[A] m := by
  obtain ⟨ω, rfl⟩ := hu m
  have h : (1 : B) ⊗ₜ[A] ω ∈ LinearMap.range (kerCotangentToTensor R A B) := by
    rw [range_kerCotangentToTensor R A B hs]
    exact Subsingleton.elim _ _
  obtain ⟨c, hc⟩ := h
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ c
  rw [kerCotangentToTensor_toCotangent] at hc
  exact ⟨a, a.property, congrArg (LinearMap.lTensor B u) hc⟩

end Adjunction

end WP.AlgebraicGeometry.MarkedCurves.Deligne
