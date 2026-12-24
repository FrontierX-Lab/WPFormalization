import Papers.WP.Proof.External.Classical.ActualIndependentScalars

/-! Reduce independently chosen chart coordinates to the two successive
transcendence hypotheses, without imposing a polynomial algebra structure. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

variable {p : Bool → A}

/-- Successive transcendence follows from independence of the two functions. -/
theorem pair_transcendental (hp : AlgebraicIndependent K p) :
    letI := (aeval (R := K) (p false)).toRingHom.toAlgebra
    Transcendental K[X] (p true) := by
  let f := aeval (R := K) (p false)
  let _ := f.toRingHom.toAlgebra
  let _ : Algebra K[X] f.range := f.rangeRestrict.toRingHom.toAlgebra
  let _ : IsScalarTower K[X] f.range A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi : Function.Injective (algebraMap K[X] f.range) := by
    intro x y h
    exact (transcendental_iff_injective.mp (hp.transcendental false)) (congrArg Subtype.val h)
  have ht := hp.transcendental_adjoin (s := {false}) (i := true) (by simp)
  rw [Set.image_singleton, Algebra.adjoin_singleton_eq_range_aeval] at ht
  exact ht.restrictScalars hi

/-- A coordinate pair and independent coefficients give a prime linear section. -/
theorem pair_section_prime [IsDomain A] [IsAlgClosed K] [Algebra.FiniteType K A] [CharZero K]
    {σ E : Type} [Fintype σ] [Field E] [Algebra K E]
    (hp : AlgebraicIndependent K p) (v : σ → A)
    {t : Option (Option (Option σ)) → E} (ht : AlgebraicIndependent K t) :
    (Ideal.span {t none ⊗ₜ[K] (1 : A) -
      specializedValue K (t ∘ some) (p false) (p true) v}).IsPrime := by
  let f := aeval (R := K) (p false)
  let _ := f.toRingHom.toAlgebra
  let _ : IsScalarTower K K[X] A := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hi : Function.Injective (algebraMap K[X] A) :=
    transcendental_iff_injective.mp (hp.transcendental false)
  have h := independent_section_prime hi (pair_transcendental hp) v ht
  rw [show algebraMap K[X] A Polynomial.X = p false from aeval_X _] at h
  exact h

end WP.NefFoundations.Hyperplane
