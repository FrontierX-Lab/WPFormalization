import Papers.WP.Proof.AlgebraicGeometry.ActualStablePointedDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteCoefficientModel

/-! Finite-coefficient models on the full stable range, including zero markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

variable {g n : ℕ} (R : Type) [CommRing R] [Algebra ℂ R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

/-- The family itself, with its stability proof and ordered markings, is
defined over a finitely generated complex subalgebra. -/
theorem exists_actualStableFiniteModel (hr : 2 < 2 * g + n) :
    ∃ (v : Finset R) (G : StableMarkedCurveFamily (stageSpec ℂ R v) g n),
      Nonempty (F ⟶ cartesianStableFamily G (baseMap ℂ R v)) :=
  exists_actualStableFiniteCoefficientModelIso R F (actualGenericStableOpen_of_range hr)

/-- The finite model has its own finite type affine ground over the original
complex point and the chosen comparison is over that point. -/
theorem exists_actualStableFiniteTypeTest (hr : 2 < 2 * g + n) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Algebra.FiniteType ℂ B)
      (G : StableMarkedCurveFamily (Spec (CommRingCat.of B)) g n)
      (f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of B)),
      f ≫ Spec.algebraMap ℂ B = Spec.algebraMap ℂ R ∧ Nonempty (F ⟶ cartesianStableFamily G f) := by
  obtain ⟨v, G, hf⟩ := exists_actualStableFiniteModel R F hr
  let B := affineFiniteCoefficientAlgebra ℂ R v
  have ht : Algebra.FiniteType ℂ B := by
    exact Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet v)
  refine ⟨B, inferInstance, inferInstance, ht, G, baseMap ℂ R v, ?_, hf⟩
  unfold baseMap Spec.algebraMap
  rw [← Spec.map_comp]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
