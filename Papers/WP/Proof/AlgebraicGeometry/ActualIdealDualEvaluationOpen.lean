import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualProjectiveEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualIntrinsicProjQuotientChartEvaluation
import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalMark

/-! The principal projective open corresponding to the original coefficient
contains every normalized affine evaluation and misses the whole marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {A B M : Type} [CommRing A] [CommRing B] [AddCommMonoid M] [Module A M]

private abbrev G := symmetricPresentationGrading
local instance evalGrading (R L : Type) [CommRing R] [AddCommMonoid L] [Module R L] :
    GradedAlgebra (G R L) := symmetricPresentation_gradedAlgebra R L

/-- The canonical affine chart of the actual projectivization for a degree-one
generator. -/
def actualEvaluationOpen (m : M) : (intrinsicSymmetricProj A M).Opens :=
  Proj.basicOpen (G A M) (symmetricPresentationGenerator A M m)

variable (f : A →+* B) (l : M →ₛₗ[f] B) (hl : Submodule.span B (Set.range l) = ⊤)
    (m : M)

/-- A generating evaluation of value one lies in the corresponding projective open. -/
theorem actualSymmetricProjEvaluation_open (hm : l m = 1) :
    actualSymmetricProjEvaluation f l hl (LinearEquiv.refl B B) ⁻¹ᵁ
      actualEvaluationOpen (A := A) m = ⊤ := by
  let e := LinearEquiv.refl B B
  let _ : IsIso (intrinsicSymmetricProj_toBase B B) :=
    intrinsicSymmetricProj_toBase_isIso_of_rankOne e
  change inv (intrinsicSymmetricProj_toBase B B) ⁻¹ᵁ
    (intrinsicSymmetricProjRestriction f l hl ⁻¹ᵁ
      Proj.basicOpen (G A M) (symmetricPresentationGenerator A M m)) = ⊤
  rw [intrinsicSymmetricProjRestriction, Proj.map_preimage_basicOpen]
  have hw : symmetricProjGradedRestriction f l (symmetricPresentationGenerator A M m) =
      symmetricPresentationGenerator B B (l m) := symmetricPresentationSemilinear_generator f l m
  have hu : IsUnit (e (l m)) := by rw [hm]; exact isUnit_one
  rw [hw, intrinsicSymmetricProj_rankOne_basicOpen_eq_top e (l m) hu]
  rfl

/-- On the actual marking quotient the original coefficient vanishes identically. -/
theorem actualIdealDualCanonicalMark_off_coefficient (I : Ideal A)
    (e : IdealDualCoefficientCokernel I ≃ₗ[A ⧸ I] A ⧸ I) :
    idealDualCanonicalMark I e ⁻¹ᵁ
      actualEvaluationOpen (A := A) (idealDualCoefficientInclusion I 1) = ⊥ := by
  let Q := IdealDualCoefficientCokernel I
  let q := idealDualCanonicalQuotient I
  let a := Ideal.Quotient.mk I
  let z := idealDualCoefficientInclusion I 1
  let N := Module.Dual A I
  let _ : IsIso (intrinsicSymmetricProj_toBase (A ⧸ I) Q) :=
    intrinsicSymmetricProj_toBase_isIso_of_rankOne e
  have hs : Submodule.span (A ⧸ I) (Set.range q) = ⊤ := by
    rw [Set.range_eq_univ.mpr (idealDualCanonicalQuotient_surjective I), Submodule.span_univ]
  have hz : q z = 0 := by
    change Submodule.Quotient.mk z = (0 : IdealDualCoefficientCokernel I)
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨1,rfl⟩
  change inv (intrinsicSymmetricProj_toBase (A ⧸ I) Q) ⁻¹ᵁ
    (intrinsicSymmetricProjRestriction a q hs ⁻¹ᵁ
      Proj.basicOpen (G A N) (symmetricPresentationGenerator A N z)) = ⊥
  rw [intrinsicSymmetricProjRestriction, Proj.map_preimage_basicOpen]
  have hw : symmetricProjGradedRestriction a q (symmetricPresentationGenerator A N z) =
      symmetricPresentationGenerator (A ⧸ I) Q (q z) :=
    symmetricPresentationSemilinear_generator a q z
  rw [hw,hz,map_zero]
  apply bot_unique
  intro x hx
  exact hx (Ideal.zero_mem _)

end WP.AlgebraicGeometry
