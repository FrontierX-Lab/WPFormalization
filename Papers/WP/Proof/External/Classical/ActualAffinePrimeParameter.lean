import Papers.WP.Proof.External.Classical.ActualPrimeSectionFromPair

/-! A prescribed fourth coordinate may be varied over infinitely many
independent coefficient values after descending an affine chart. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {E A : Type} [Field E] [CommRing A] [Algebra E A]
variable {K : Subfield E} [IsAlgClosed K] [CharZero E] {S : Subalgebra K A}
  [IsDomain A] [Algebra.FiniteType K S]

/-- Transfer the prime section back through the chosen chart isomorphism. -/
theorem model_section_prime (hS : Function.Bijective (chartMap S))
    (p : Bool → S) (hp : AlgebraicIndependent K p) (z : S)
    {t : Option (Option (Option Unit)) → E} (ht : AlgebraicIndependent K t) :
    (Ideal.span {algebraMap E A (t none) +
      (p false : A) * algebraMap E A (-t (some none)) +
      (p true : A) * algebraMap E A (-t (some (some none))) +
      (z : A) * algebraMap E A (-t (some (some (some ()))))}).IsPrime := by
  let e := AlgEquiv.ofBijective (chartMap S) hS
  let q := t none ⊗ₜ[K] (1 : S) -
    specializedValue K (t ∘ some) (p false) (p true) (fun _ => z)
  have hq : (Ideal.span {q}).IsPrime := pair_section_prime hp _ ht
  have he := Ideal.map_isPrime_of_equiv e (I := Ideal.span {q})
  rw [Ideal.map_span, Set.image_singleton] at he
  have h : e q = algebraMap E A (t none) +
      (p false : A) * algebraMap E A (-t (some none)) +
      (p true : A) * algebraMap E A (-t (some (some none))) +
      (z : A) * algebraMap E A (-t (some (some (some ())))) := by
    change chartMap S q = _
    simp [q, specializedValue, chartMap_tmul, Algebra.smul_def]
    ring
  rwa [h] at he

end WP.NefFoundations.Hyperplane
