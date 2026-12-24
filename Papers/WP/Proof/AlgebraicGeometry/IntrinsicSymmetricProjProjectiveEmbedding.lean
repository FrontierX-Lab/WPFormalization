import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjProper
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback
import Papers.WP.Proof.Geometry.Node.SurjectiveGradedProjClosedImmersion

/-! A finite original module gives an actual closed immersion of its Proj into
the original polynomial projective space of a finite generating family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory WP.Geometry

namespace WP.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R M : Type} [CommRing R] [AddCommMonoid M] [Module R M]

private abbrev H := symmetricPresentationGrading R M
local instance finiteSymmetricPresentationGrading : GradedAlgebra (H (R := R) (M := M)) :=
  symmetricPresentation_gradedAlgebra R M

variable {ι : Type} (v : ι → M)

private abbrev G := MvPolynomial.homogeneousSubmodule ι R
private def f : MvPolynomial ι R →ₐ[R] SymmetricPresentation R M :=
  MvPolynomial.aeval (symmetricPresentationGenerator R M ∘ v)

private theorem f_mem (n : ℕ) {x : MvPolynomial ι R} (hx : x ∈ G (R := R) n) :
    f v x ∈ H (R := R) (M := M) n := by
  let U := G (R := R) (ι := ι)
  let V := H (R := R) (M := M)
  have h₁ : (U 1).map (f v).toLinearMap ≤ V 1 := by
    change (MvPolynomial.homogeneousSubmodule ι R 1).map (f v).toLinearMap ≤ V 1
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (f v) (MvPolynomial.X i) ∈ V 1
    rw [f, MvPolynomial.aeval_X, show V 1 = LinearMap.range (symmetricPresentationGenerator R M) from
      symmetricPresentation_degreeOne R M]
    exact ⟨v i, rfl⟩
  have hmap : (U n).map (f v).toLinearMap ≤ V n := by
    change (MvPolynomial.homogeneousSubmodule ι R n).map (f v).toLinearMap ≤ V n
    rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow,
      show V n = V 1 ^ n from polynomialQuotient_component_pow (symmetricLinearityIdeal R M) n]
    exact pow_le_pow_left' h₁ n
  exact hmap (Submodule.mem_map_of_mem hx)

private def gradedF : G (R := R) (ι := ι) →+*ᵍ H (R := R) (M := M) where
  toRingHom := (f v).toRingHom
  map_mem {n} {_} hx := f_mem v n hx

private theorem f_surjective (hv : Submodule.span R (Set.range v) = ⊤) : Function.Surjective (f (R := R) v) := by
  let T := AlgHom.range (f (R := R) v)
  have hg (m : M) : symmetricPresentationGenerator R M m ∈ T := by
    have hm : m ∈ Submodule.span R (Set.range v) := by rw [hv]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
    | zero => rw [map_zero]; exact T.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact T.smul_mem hx r
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk (symmetricLinearityIdeal R M) p ∈ T
  induction p using MvPolynomial.induction_on with
  | C r => exact T.algebraMap_mem r
  | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
  | mul_X p m hp =>
    rw [map_mul]
    exact T.mul_mem hp (hg m)

private def projectiveEmbedding (hv : Submodule.span R (Set.range v) = ⊤) :
    intrinsicSymmetricProj R M ⟶ Proj (G (R := R) (ι := ι)) :=
  Proj.map (gradedF v) (SurjectiveGradedProj.relevant _ (f_surjective v hv))

private theorem projectiveEmbedding_over (hv : Submodule.span R (Set.range v) = ⊤) :
    projectiveEmbedding v hv ≫ gradedProjToCoefficients (G (R := R) (ι := ι)) =
      intrinsicSymmetricProj_toBase R M := by
  unfold projectiveEmbedding gradedProjToCoefficients intrinsicSymmetricProj_toBase
  rw [← Category.assoc, proj_map_toSpecZero, Category.assoc, ← Spec.map_comp]
  apply congrArg (Proj.toSpecZero (H (R := R) (M := M)) ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply Subtype.ext
  exact (f v).commutes r

/-- The actual intrinsic Proj of a finite module embeds in finite polynomial
projective space by a closed immersion over the original affine base. -/
theorem intrinsicSymmetricProj_exists_finite_projective_embedding [Module.Finite R M] :
    ∃ (ι : Type) (_ : Finite ι)
      (j : intrinsicSymmetricProj R M ⟶ Proj (MvPolynomial.homogeneousSubmodule ι R)),
      IsClosedImmersion j ∧
        j ≫ gradedProjToCoefficients (MvPolynomial.homogeneousSubmodule ι R) =
          intrinsicSymmetricProj_toBase R M := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let v : s → M := Subtype.val
  have hv : Submodule.span R (Set.range v) = ⊤ := by
    rw [show Set.range v = (s : Set M) from Subtype.range_coe]
    exact hs
  exact ⟨s, inferInstance, projectiveEmbedding v hv,
    SurjectiveGradedProj.map_isClosedImmersion _ (f_surjective v hv), projectiveEmbedding_over v hv⟩

end WP.AlgebraicGeometry
