import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericLineEtale

/-! Read the étale map of affine windows as a compatible algebra map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped TensorProduct nonZeroDivisors
open IsLocalRing StableBranchCover WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents

variable {G P A B L : Type} [CommRing G] [CommRing P] [CommRing A] [CommRing B]
    [CommRing L] [Algebra G P] [Algebra G L] [Algebra A L] [Algebra A B] [Algebra P B]

theorem node_tensor_algebra
    (z : Spec (CommRingCat.of (L ⊗[A] B)) ⟶ Spec (CommRingCat.of (L ⊗[G] P)))
    (he : Etale z) (hz : z ≫ Spec.algebraMap L (L ⊗[G] P) = Spec.algebraMap L (L ⊗[A] B))
    (hp : z ≫ tensorRight G P L = tensorRight A B L ≫ Spec.algebraMap P B) :
    ∃ _ : Algebra (L ⊗[G] P) (L ⊗[A] B),
      IsScalarTower L (L ⊗[G] P) (L ⊗[A] B) ∧
      Algebra.FormallyUnramified (L ⊗[G] P) (L ⊗[A] B) ∧
      ∀ z : P, (1 : L) ⊗ₜ[A] algebraMap P B z =
        algebraMap (L ⊗[G] P) (L ⊗[A] B) (1 ⊗ₜ[G] z) := by
  let _ := (Spec.preimage z).hom.toAlgebra
  have hf : Spec.algebraMap (L ⊗[G] P) (L ⊗[A] B) = z := Spec.map_preimage z
  have : Algebra.Etale (L ⊗[G] P) (L ⊗[A] B) := affine_etale (hf.symm ▸ he)
  rw [← hf] at hz hp
  unfold Spec.algebraMap at hz
  rw [← Spec.map_comp] at hz
  have ht : IsScalarTower L (L ⊗[G] P) (L ⊗[A] B) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    exact (ConcreteCategory.congr_hom (Spec.map_injective hz) x).symm
  refine ⟨inferInstance, ht, inferInstance, ?_⟩
  unfold tensorRight Spec.algebraMap at hp
  rw [← Spec.map_comp, ← Spec.map_comp] at hp
  intro p
  exact (ConcreteCategory.congr_hom (Spec.map_injective hp) p).symm

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
