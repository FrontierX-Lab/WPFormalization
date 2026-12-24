import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeEtaleCoordinates
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The ordinary critical zero locus is an actual étale base when its differential matrix is invertible. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra KaehlerDifferential Module TensorProduct

namespace WP.AlgebraicGeometry

/-- The literal zero section in polynomial coordinates is the base ring. -/
def relativeNodeZeroSectionAlgEquiv (R ι : Type*) [CommRing R] :
    (MvPolynomial ι R ⧸ MvPolynomial.idealOfVars ι R) ≃ₐ[R] R := by
  let P := MvPolynomial ι R
  let I := MvPolynomial.idealOfVars ι R
  let z : (P ⧸ I) →ₐ[R] R := Ideal.Quotient.liftₐ I (MvPolynomial.aeval (fun _ : ι => (0 : R))) (by
    change Ideal.span (Set.range (MvPolynomial.X : ι → P)) ≤
      RingHom.ker (MvPolynomial.aeval (fun _ : ι => (0 : R))).toRingHom
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker])
  let w : R →ₐ[R] P ⧸ I := Algebra.ofId R (P ⧸ I)
  refine AlgEquiv.ofAlgHom z w ?_ ?_
  · exact Subsingleton.elim _ _
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    have h : Ideal.Quotient.mk I (MvPolynomial.X i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    change w (z (Ideal.Quotient.mk I (MvPolynomial.X i))) = Ideal.Quotient.mk I (MvPolynomial.X i)
    rw [h, map_zero, map_zero]

private theorem etaleQuotientMap {P A : Type*} [CommRing P] [CommRing A] [Algebra P A]
    [Etale P A] (I : Ideal P) : Etale (P ⧸ I) (A ⧸ I.map (algebraMap P A)) :=
  .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).symm

/-- The simultaneous zero locus of regular functions with full differential basis is genuinely étale over the base. -/
theorem relativeNodeEtaleZeroSection_of_basis
    {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Finite ι] [Smooth R A]
    (c : ι → A) (b : Basis ι A Ω[A⁄R]) (hBasis : ∀ i, b i = KaehlerDifferential.D R A (c i)) :
    Etale R (A ⧸ Ideal.span (Set.range c)) := by
  let P := MvPolynomial ι R
  let I := MvPolynomial.idealOfVars ι R
  let : Algebra P A := (MvPolynomial.aeval c).toRingHom.toAlgebra
  let : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq fun t =>
    ((MvPolynomial.aeval c).commutes t).symm
  let : Etale P A := relativeNodeEtaleCoordinates_of_basis c b hBasis
  let PI := P ⧸ I
  let J := I.map (algebraMap P A)
  let : Etale R PI := Algebra.Etale.of_equiv (relativeNodeZeroSectionAlgEquiv R ι).symm
  let : Etale PI (A ⧸ J) := etaleQuotientMap I
  let : IsScalarTower R PI (A ⧸ J) := IsScalarTower.of_algebraMap_eq (R := R) (S := PI) (A := A ⧸ J) fun r => by
    change Ideal.Quotient.mk J (algebraMap R A r) =
      Ideal.Quotient.mk J (algebraMap P A (algebraMap R P r))
    rw [IsScalarTower.algebraMap_apply R P A]
  have hAJ : Etale R (A ⧸ J) := Algebra.Etale.comp R PI (A ⧸ J)
  have hJ : J = Ideal.span (Set.range c) := by
    change (Ideal.span (Set.range (MvPolynomial.X : ι → P))).map (algebraMap P A) = _
    rw [Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    exact MvPolynomial.aeval_X c i
  exact hJ ▸ hAJ

end WP.AlgebraicGeometry
