import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceIntrinsicDegreeOne

/-! Two actual presentations of the same marked section have their canonical graded incidence transition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 1024

open WP.Geometry TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

private def symmetricAlgebraLinearEquiv {S M N : Type*} [CommRing S]
    [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N] (e : M ≃ₗ[S] N) :
    SymmetricAlgebra S M ≃ₐ[S] SymmetricAlgebra S N := by
  let f := SymmetricAlgebra.lift ((SymmetricAlgebra.ι S N).comp e.toLinearMap)
  let g := SymmetricAlgebra.lift ((SymmetricAlgebra.ι S M).comp e.symm.toLinearMap)
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply SymmetricAlgebra.algHom_ext
    ext x
    change f (g (SymmetricAlgebra.ι S N x)) = _
    simp [f, g]
  · apply SymmetricAlgebra.algHom_ext
    ext x
    change g (f (SymmetricAlgebra.ι S M x)) = _
    simp [f, g]

private theorem symmetricAlgebraLinearEquiv_ι {S M N : Type*} [CommRing S]
    [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N] (e : M ≃ₗ[S] N) (x : M) :
    symmetricAlgebraLinearEquiv e (SymmetricAlgebra.ι S M x) = SymmetricAlgebra.ι S N (e x) :=
  SymmetricAlgebra.lift_ι_apply _ _

variable {B : Type} [CommRing B] (u₁ v₁ u₂ v₂ : B)
local instance transitionOriginalRings (u v : B) : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

variable (S : Type) [CommRing S] [Algebra (OriginalRing u₁ v₁) S] [Algebra (OriginalRing u₂ v₂) S]
  [Module.Flat (OriginalRing u₁ v₁) S] [Module.Flat (OriginalRing u₂ v₂) S]

private abbrev J₁ := extendedMarkedNodeIdeal u₁ v₁ S
private abbrev J₂ := extendedMarkedNodeIdeal u₂ v₂ S
private abbrev D₁ := Module.Dual S (J₁ u₁ v₁ S)
private abbrev D₂ := Module.Dual S (J₂ u₂ v₂ S)
private abbrev Q₁ := ExtendedGradedIncidenceAlgebra u₁ v₁ S
private abbrev Q₂ := ExtendedGradedIncidenceAlgebra u₂ v₂ S
private abbrev H₁ := extendedGradedIncidenceGrading u₁ v₁ S
private abbrev H₂ := extendedGradedIncidenceGrading u₂ v₂ S

/-- The two actual flat incidence presentations of the same intrinsic marked ideal have
an algebra transition preserving every homogeneous degree and each actual dual generator. -/
theorem actualMarkedIncidenceTransition_of_ideal_eq
    (h : J₁ u₁ v₁ S = J₂ u₂ v₂ S) :
    let d := LinearEquiv.arrowCongr
      (LinearEquiv.ofEq (J₁ u₁ v₁ S) (J₂ u₂ v₂ S) h) (LinearEquiv.refl S S)
    ∃ e : Q₁ u₁ v₁ S ≃ₐ[S] Q₂ u₂ v₂ S,
      (∀ n (x : Q₁ u₁ v₁ S), e x ∈ H₂ u₂ v₂ S n ↔ x ∈ H₁ u₁ v₁ S n) ∧
      ∀ x : D₁ u₁ v₁ S,
        e (markedNodeDualExtendedGradedIncidenceIso u₁ v₁ S (SymmetricAlgebra.ι S _ x)) =
          markedNodeDualExtendedGradedIncidenceIso u₂ v₂ S (SymmetricAlgebra.ι S _ (d x)) := by
  intro d
  let f := markedNodeDualExtendedGradedIncidenceIso u₁ v₁ S
  let g := markedNodeDualExtendedGradedIncidenceIso u₂ v₂ S
  let k := symmetricAlgebraLinearEquiv d
  let e := f.symm.trans (k.trans g)
  have he (x : D₁ u₁ v₁ S) :
      e (f (SymmetricAlgebra.ι S _ x)) = g (SymmetricAlgebra.ι S _ (d x)) := by
    change g (k (f.symm (f (SymmetricAlgebra.ι S _ x)))) = _
    rw [f.symm_apply_apply, symmetricAlgebraLinearEquiv_ι]
  have heInv (x : D₂ u₂ v₂ S) :
      e.symm (g (SymmetricAlgebra.ι S _ x)) = f (SymmetricAlgebra.ι S _ (d.symm x)) := by
    apply e.injective
    rw [e.apply_symm_apply, he, d.apply_symm_apply]
  have hRange₁ : LinearMap.range (f.toLinearMap.comp (SymmetricAlgebra.ι S (D₁ u₁ v₁ S))) =
      H₁ u₁ v₁ S 1 := extendedIncidence_degreeOne_eq_intrinsicDualRange u₁ v₁ S
  have hRange₂ : LinearMap.range (g.toLinearMap.comp (SymmetricAlgebra.ι S (D₂ u₂ v₂ S))) =
      H₂ u₂ v₂ S 1 := extendedIncidence_degreeOne_eq_intrinsicDualRange u₂ v₂ S
  have hF {x : Q₁ u₁ v₁ S} (hx : x ∈ H₁ u₁ v₁ S 1) : e x ∈ H₂ u₂ v₂ S 1 := by
    rw [← hRange₁] at hx
    rw [← hRange₂]
    obtain ⟨y, hy⟩ := hx
    exact ⟨d y, (he y).symm.trans (congrArg e hy)⟩
  have hG {x : Q₂ u₂ v₂ S} (hx : x ∈ H₂ u₂ v₂ S 1) : e.symm x ∈ H₁ u₁ v₁ S 1 := by
    rw [← hRange₂] at hx
    rw [← hRange₁]
    obtain ⟨y, hy⟩ := hx
    exact ⟨d.symm y, (heInv y).symm.trans (congrArg e.symm hy)⟩
  let I₁ := extendedGradedIncidenceIdeal u₁ v₁ S
  let I₂ := extendedGradedIncidenceIdeal u₂ v₂ S
  have hVar₁ (i : Fin 2) : Ideal.Quotient.mk I₁ (MvPolynomial.X i) ∈ H₁ u₁ v₁ S 1 :=
    ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X S i, rfl⟩
  have hVar₂ (i : Fin 2) : Ideal.Quotient.mk I₂ (MvPolynomial.X i) ∈ H₂ u₂ v₂ S 1 :=
    ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X S i, rfl⟩
  refine ⟨e, fun n x => ⟨?_, ?_⟩, he⟩
  · intro hx
    have hxx := polynomialQuotient_component_map I₂ I₁ e.symm.toAlgHom (fun i => hG (hVar₂ i)) n (e x) hx
    change e.symm (e x) ∈ H₁ u₁ v₁ S n at hxx
    rwa [e.symm_apply_apply] at hxx
  · exact polynomialQuotient_component_map I₁ I₂ e.toAlgHom (fun i => hF (hVar₁ i)) n x

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
