import Papers.WP.Proof.AlgebraicGeometry.ActualHomogeneousIdealQuotientGrading
import Papers.WP.Proof.AlgebraicGeometry.ActualProjSurjectiveGradedClosedImmersion
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! A zero-dimensional actual homogeneous quotient of a proper projective
scheme is finite over the field, with its full scheme structure. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

universe u

private theorem finite_of_proper_dim_le_zero {K : Type u} [Field K] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (CommRingCat.of K)) [IsProper p] (hDim : topologicalKrullDim Z ≤ 0) :
    IsFinite p := by
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian p
  let : IsLocallyArtinian Z := IsLocallyArtinian.of_topologicalKrullDim_le_zero hDim
  let : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace p
  let : Finite Z := finite_of_compact_of_discrete
  let : LocallyQuasiFinite p :=
    LocallyQuasiFinite.of_finite_preimage_singleton p fun _ => Set.toFinite _
  exact IsFinite.of_isProper_of_locallyQuasiFinite p

/-- The original projective closed immersion cut out by a homogeneous
ideal is finite over the original field when its support has dimension zero. -/
theorem actualProjHomogeneousQuotient_finite_of_dim_le_zero
    {K A σ : Type u} [Field K] [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (I : HomogeneousIdeal 𝒜)
    (p : Proj 𝒜 ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (hDim : topologicalKrullDim (Proj (actualHomogeneousQuotientGrade 𝒜 I)) ≤ 0) :
    IsFinite ((actualProjMapOfSurjective (actualHomogeneousQuotientMk 𝒜 I)
      Ideal.Quotient.mk_surjective) ≫ p) := by
  let q := actualHomogeneousQuotientMk 𝒜 I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let i := actualProjMapOfSurjective q hq
  let : IsClosedImmersion i := actualProjMapOfSurjective_isClosedImmersion q hq
  exact finite_of_proper_dim_le_zero (i ≫ p) hDim

end WP.AlgebraicGeometry
