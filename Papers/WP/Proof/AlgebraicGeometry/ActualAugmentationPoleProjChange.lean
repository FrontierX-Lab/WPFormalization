import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualPoleTensorEquiv
import Papers.WP.Proof.AlgebraicGeometry.ActualAugmentationPoleBaseChange
import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalMarkRestriction

/-! Cartesian base change of the actual symmetric projectivization and
its quotient marking under an arbitrary local change of ground ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct IsLocalRing AlgebraicGeometry CategoryTheory CategoryTheory.Limits
attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The Cartesian projection and the quotient-mark equality as a single datum
on a pair of original affine schemes. -/
structure ActualMarkedDualProjChange {A D : Type} [CommRing A] [CommRing D]
    (I : Ideal A) (J : Ideal D) (φ : A →+* D) where
  hom : intrinsicSymmetricProj D (Module.Dual D J) ⟶ intrinsicSymmetricProj A (Module.Dual A I)
  ideal : I ≤ J.comap φ
  square : IsPullback hom (intrinsicSymmetricProj_toBase D (Module.Dual D J))
    (intrinsicSymmetricProj_toBase A (Module.Dual A I)) (Spec.map (CommRingCat.ofHom φ))
  marked : ∀ (e : IdealDualCoefficientCokernel I ≃ₗ[A ⧸ I] A ⧸ I)
    (e' : IdealDualCoefficientCokernel J ≃ₗ[D ⧸ J] D ⧸ J),
    idealDualCanonicalMark J e' ≫ hom =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap J φ ideal)) ≫ idealDualCanonicalMark I e

variable {R A S : Type} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A]
    [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (ε : A →ₐ[R] R)

private abbrev I := RingHom.ker ε.toRingHom
private abbrev J := RingHom.ker (baseChangedAugmentation (T := S) ε).toRingHom

set_option maxHeartbeats 2100000 in
-- Use the split augmentation to identify the ideal and the pole to identify its dual.
/-- The actual ideal-dual projectivization and mark are preserved after
arbitrary local ground change, assuming detection only on the original
residue field and faithful coefficients on the new chart. -/
theorem actualAugmentationPoleProj_change
    (τ : Module.Dual A (I ε))
    (e : IdealDualCoefficientCokernel (I ε) ≃ₗ[A ⧸ I ε] A ⧸ I ε)
    (hu : IsUnit (e (idealDualCanonicalQuotient (I ε) τ)))
    (hτ : ∀ r : A, ∃ x : I ε, (1 : ResidueField R) ⊗ₜ[R] (τ x - r * x.val) ≠ 0)
    (e' : IdealDualCoefficientCokernel (J (S := S) ε) ≃ₗ[(S ⊗[R] A) ⧸ J (S := S) ε]
      (S ⊗[R] A) ⧸ J (S := S) ε)
    (hi : Function.Injective (idealDualCoefficientInclusion (J (S := S) ε))) :
    Nonempty (ActualMarkedDualProjChange (I ε) (J (S := S) ε) (algebraMap A (S ⊗[R] A))) := by
  let E := affineAugmentationIdealBaseChange (T := S) ε
  have he (x : I ε) : (E ((1 : S ⊗[R] A) ⊗ₜ[A] x)).val = algebraMap A (S ⊗[R] A) x.val := by
    unfold E
    rw [Algebra.TensorProduct.one_def, affineAugmentationIdealBaseChange_tmul, one_mul]
    rfl
  have hI : I ε ≤ (J (S := S) ε).comap (algebraMap A (S ⊗[R] A)) := by
    intro x hx
    change algebraMap A (S ⊗[R] A) x ∈ J ε
    rw [← show (E ((1 : S ⊗[R] A) ⊗ₜ[A] (⟨x,hx⟩ : I ε))).val = _ from he ⟨x,hx⟩]
    exact Subtype.property _
  have hs := actualAugmentationPole_span ε τ hτ e'
  have hu' := actualAugmentationPole_unit ε τ hτ e'
  refine ⟨intrinsicSymmetricProjRestriction _ (actualIdealDualPull E) hs, hI,
    actualIdealDualPoleProj_isPullback E he τ e e' hu hu' hi hs, ?_⟩
  exact idealDualCanonicalMark_naturality _ _ _ hI _ (actualIdealDualPull_coefficient E he) hs

end WP.AlgebraicGeometry.MarkedCurves
