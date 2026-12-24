import Papers.WP.Proof.External.Classical.ActualAffinePrimeParameter

/-! An affine Bertini pencil over an uncountable algebraically closed field
of characteristic zero. The moving direction may be prescribed in advance. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {E A : Type} [Field E] [CommRing A] [Algebra E A]
variable [IsAlgClosed E] [CharZero E] [Uncountable E] [IsDomain A] [Algebra.FiniteType E A]

omit [IsAlgClosed E] [Algebra.FiniteType E A] in
private theorem prime_parameter_family {K : Subfield E} [IsAlgClosed K] [Countable K]
    {S : Subalgebra K A} [Algebra.FiniteType K S] (hS : Function.Bijective (chartMap S))
    (q : Bool → S) (hq : AlgebraicIndependent K q) (w : S) :
    ∃ a b c : E, {d : E | (Ideal.span {algebraMap E A a +
      (q false : A) * algebraMap E A b + (q true : A) * algebraMap E A c +
      (w : A) * algebraMap E A d}).IsPrime}.Infinite := by
  obtain ⟨t, ht⟩ := independent_scalars K E (Option (Option (Option ℕ)))
  refine ⟨t none, -t (some none), -t (some (some none)), ?_⟩
  let d : ℕ → E := fun n => -t (some (some (some n)))
  have hd : Function.Injective d := by
    intro i j h
    exact Option.some.inj (Option.some.inj (Option.some.inj (ht.injective (neg_injective h))))
  apply (Set.infinite_range_of_injective hd).mono
  rintro _ ⟨n, rfl⟩
  let f := Option.map (Option.map (Option.map fun _ : Unit => n))
  have hf : Function.Injective f := Option.map_injective (Option.map_injective
    (Option.map_injective (Function.injective_of_subsingleton _)))
  have h := model_section_prime hS q hq w (ht.comp f hf)
  exact h

/-- Fix a moving direction z. Three coefficients can be chosen so that
infinitely many choices of the fourth give prime principal ideals. In particular
one can simultaneously avoid any finite set of parameters in this pencil. -/
theorem affine_bertini_pencil (p : Bool → A) (hp : AlgebraicIndependent E p) (z : A) :
    ∃ a b c : E, {d : E | (Ideal.span {algebraMap E A a +
      p false * algebraMap E A b + p true * algebraMap E A c +
      z * algebraMap E A d}).IsPrime}.Infinite := by
  obtain ⟨K, hk, ha, _, S, hft, hs, hS⟩ := countable_affine_model
    ((Set.finite_range p).insert z) (Set.countable_empty (α := E))
  let q : Bool → S := fun i => ⟨p i, hs (.inr (Set.mem_range_self i))⟩
  let w : S := ⟨z, hs (Set.mem_insert z _)⟩
  have hp' : AlgebraicIndependent K p :=
    AlgebraicIndependent.restrictScalars (algebraMap K E).injective hp
  have hq : AlgebraicIndependent K q := AlgebraicIndependent.of_comp S.val (x := q) hp'
  exact prime_parameter_family hS q hq w

end WP.NefFoundations.Hyperplane
