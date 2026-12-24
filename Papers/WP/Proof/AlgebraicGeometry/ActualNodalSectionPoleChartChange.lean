import Papers.WP.Proof.AlgebraicGeometry.ActualAugmentationPoleChartChange
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalWholeAffineMarkLine
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionIdealFaithful

/-! Arbitrary local change of ground ring on an actual affine chart of
the ideal-dual projectivization of a nodal section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] {Z : Type} [CommRing Z]

private theorem change_identified {A D : Type} [CommRing A] [Algebra R A]
    [CommRing D] [IsNoetherianRing D] [Algebra S D]
    (ε : A →ₐ[R] R) (η : D →ₐ[S] S) (φ : A →+* D)
    (hφ : η.toRingHom.comp φ = (algebraMap R S).comp ε.toRingHom)
    (w : (S ⊗[R] A) ≃ₐ[S] D) (hw : ∀ a : A, w ((1 : S) ⊗ₜ[R] a) = φ a)
    (I : Ideal A) (J : Ideal D) (hI : I = RingHom.ker ε.toRingHom)
    (hJ : J = RingHom.ker η.toRingHom)
    (τ : Module.Dual A I) (e : IdealDualCoefficientCokernel I ≃ₗ[A ⧸ I] A ⧸ I)
    (hu : IsUnit (e (idealDualCanonicalQuotient I τ)))
    (π : A →+* Z) (hπ : ∀ r : R, ¬ IsUnit r → π (algebraMap R A r) = 0)
    (hτ : ∀ r : A, ∃ x : I, π (τ x - r * x.val) ≠ 0)
    (e' : IdealDualCoefficientCokernel J ≃ₗ[D ⧸ J] D ⧸ J)
    (hi : Function.Injective (idealDualCoefficientInclusion J)) :
    Nonempty (ActualMarkedDualProjChange I J φ) := by
  subst I J
  exact actualAugmentationPole_chartChange ε η φ hφ w hw τ e hu
    (actualIdealDualPole_nonScalar_residue _ τ π hπ hτ) e' hi

variable [IsNoetherianRing S] {X Y : Scheme.{0}} [IsLocallyNoetherian Y]
    {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of S)}
    [IsProper p] [Flat p] [GeometricallyReduced p] [GeometricallyConnected p]
    {g : Y ⟶ X} (H : IsPullback g p q (Spec.algebraMap R S))
    (σ : Spec (CommRingCat.of R) ⟶ X) [IsClosedImmersion σ]
    (t : Spec (CommRingCat.of S) ⟶ Y) [IsClosedImmersion t]
    (B : X.affineOpens)

private abbrev I := σ.ker.ideal B
private abbrev A := Γ(X, B.val)

include H

set_option maxHeartbeats 2500000 in
-- Identify the actual rings of the two scheme opens and both genuine augmentation ideals.
/-- The actual preimage affine chart has the marked Cartesian projectivization.
No flatness of the map between ground schemes is used. -/
theorem actualNodalSectionPole_chartChange
    (hσ : σ ≫ q = 𝟙 _) (ht : t ≫ p = 𝟙 _) (hgt : t ≫ g = Spec.algebraMap R S ≫ σ)
    (hNodal : HasActualNodalFieldFibres p) (hB : σ ⁻¹ᵁ B.val = ⊤)
    (hC : IsAffineOpen (g ⁻¹ᵁ B.val))
    (τ : Module.Dual (A B) (I σ B))
    (e : IdealDualCoefficientCokernel (I σ B) ≃ₗ[A B ⧸ I σ B] A B ⧸ I σ B)
    (hu : IsUnit (e (idealDualCanonicalQuotient (I σ B) τ)))
    (π : A B →+* Z) (hπ : ∀ r : R, ¬ IsUnit r → π (affineGroundConstants q B.val r) = 0)
    (hτ : ∀ r : A B, ∃ x : I σ B, π (τ x - r * x.val) ≠ 0) :
    Nonempty (ActualMarkedDualProjChange (I σ B) (t.ker.ideal ⟨g ⁻¹ᵁ B.val,hC⟩)
      (g.app B.val).hom) := by
  let C : Y.affineOpens := ⟨g ⁻¹ᵁ B.val,hC⟩
  have htC : t ⁻¹ᵁ C.val = ⊤ := by
    change t ⁻¹ᵁ g ⁻¹ᵁ B.val = ⊤
    rw [← Scheme.Hom.comp_preimage, hgt, Scheme.Hom.comp_preimage, hB,
      Scheme.Hom.preimage_top]
  let _ : Algebra R (A B) := (affineGroundConstants q B.val).hom.toAlgebra
  let _ : Algebra S Γ(Y, C.val) := (affineGroundConstants p C.val).hom.toAlgebra
  let _ : IsNoetherianRing Γ(Y, C.val) := IsLocallyNoetherian.component_noetherian C
  let ε := actualMarkedOpenEvaluationAlgHom q σ hσ B.val hB.ge
  let η := actualMarkedOpenEvaluationAlgHom p t ht C.val htC.ge
  let w := affineSectionTensorEquiv H B.val B.property
  have hw (a : A B) : w ((1 : S) ⊗ₜ[R] a) = g.app B.val a := by
    unfold w
    rw [affineSectionTensorEquiv_tmul H B.val B.property, map_one, one_mul]
  obtain ⟨e'⟩ := actualNodalSection_wholeAffineLine p t C ht htC hNodal
  exact change_identified ε η (g.app B.val).hom
    (actualMarkedOpenEvaluation_scalarChange g σ t hgt B.val hB.ge htC.ge) w hw
    (I σ B) (t.ker.ideal C) (actualMarkedOpenEvaluation_kernel σ B hB)
    (actualMarkedOpenEvaluation_kernel t C htC) τ e hu π hπ hτ e'
    (actualNodalSectionIdeal_coefficient_injective p t ht hNodal C)

end WP.AlgebraicGeometry.MarkedCurves
