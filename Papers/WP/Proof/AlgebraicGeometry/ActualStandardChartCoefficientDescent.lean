import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.TensorProduct.Maps

/-! Actual étale and standard smooth affine charts descend over any family
of coefficient subalgebras containing each finite subset of the ground ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra A B]
  {I : Type} (C : I → Subalgebra K A)
  (hCover : ∀ s : Finset A, ∃ i, ∀ a ∈ s, a ∈ C i)

include hCover

/-- An étale affine algebra descends to one of the supplied coefficient
subalgebras, with the scalar isomorphism over the actual original ring. -/
theorem exists_actualEtaleModel_over_coveringSubalgebras [Algebra.Etale A B] :
    ∃ (i : I) (E : Type) (_ : CommRing E) (_ : Algebra (C i) E),
      Algebra.Etale (C i) E ∧ Nonempty (A ⊗[C i] E ≃ₐ[A] B) := by
  obtain ⟨D, E, _, _, hD, hEtale, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg K A B
  obtain ⟨s, hs⟩ := hD
  obtain ⟨i, h⟩ := hCover s
  have hDC : D ≤ C i := by
    rw [← hs]
    exact Algebra.adjoin_le (fun a ha ↦ h a ha)
  let _ : Algebra D (C i) := (Subalgebra.inclusion hDC).toRingHom.toAlgebra
  let _ : IsScalarTower D (C i) A := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra.Etale D E := hEtale
  exact ⟨i, (C i) ⊗[D] E, inferInstance, inferInstance, inferInstance,
    ⟨(Algebra.TensorProduct.cancelBaseChange D (C i) A A E).trans e.symm⟩⟩

/-- Standard smooth affine charts retain their relative dimension when
they descend to the supplied coefficient subalgebras. -/
theorem exists_actualStandardSmoothModel_over_coveringSubalgebras
    (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n A B] :
    ∃ (i : I) (E : Type) (_ : CommRing E) (_ : Algebra (C i) E),
      Algebra.IsStandardSmoothOfRelativeDimension n (C i) E ∧
        Nonempty (A ⊗[C i] E ≃ₐ[A] B) := by
  obtain ⟨D, E, _, _, hD, hSmooth, ⟨e⟩⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_subalgebra_fg K A B n
  obtain ⟨s, hs⟩ := hD
  obtain ⟨i, h⟩ := hCover s
  have hDC : D ≤ C i := by
    rw [← hs]
    exact Algebra.adjoin_le (fun a ha ↦ h a ha)
  let _ : Algebra D (C i) := (Subalgebra.inclusion hDC).toRingHom.toAlgebra
  let _ : IsScalarTower D (C i) A := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra.IsStandardSmoothOfRelativeDimension n D E := hSmooth
  exact ⟨i, (C i) ⊗[D] E, inferInstance, inferInstance, inferInstance,
    ⟨(Algebra.TensorProduct.cancelBaseChange D (C i) A A E).trans e.symm⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
