import Papers.WP.Proof.External.Classical.ActualAffineBertiniPencil

/-! A nonmaximal prime detects a transcendental affine coordinate. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]


theorem generator_mod_prime {s : Set A} (hs : Algebra.adjoin K s = ⊤)
    (I : Ideal A) [I.IsPrime] (hi : ¬ I.IsMaximal) :
    ∃ x ∈ s, Transcendental K (Ideal.Quotient.mkₐ K I x) := by
  let f := Ideal.Quotient.mkₐ K I
  by_contra! h
  have ha : (Algebra.adjoin K (f '' s)).IsAlgebraic := by
    apply Algebra.isAlgebraic_adjoin_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact not_not.mp (h x hx)
  let _ : Algebra.IsAlgebraic K (A ⧸ I) := by
    constructor
    intro y
    apply ha
    rw [← AlgHom.map_adjoin, hs]
    obtain ⟨x, hx⟩ := Ideal.Quotient.mkₐ_surjective K I y
    exact ⟨x, trivial, hx⟩
  let _ : Algebra.IsIntegral K (A ⧸ I) := Algebra.IsAlgebraic.isIntegral
  exact hi (Ideal.Quotient.maximal_of_isField I
    (isField_of_isIntegral_of_isField' (Field.toIsField K)))

theorem injective_mod_prime_on_coordinate {I : Ideal A} {x : A}
    (hx : Transcendental K (Ideal.Quotient.mkₐ K I x))
    {u : Algebra.adjoin K ({x} : Set A)} (hu : (u : A) ∈ I) : u = 0 := by
  have h : (u : A) ∈ (aeval (R := K) x).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact u.property
  obtain ⟨p, hp⟩ := h
  change aeval x p = (u : A) at hp
  have hz : aeval (Ideal.Quotient.mkₐ K I x) p = 0 := by
    rw [aeval_algHom_apply, hp]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hu
  apply Subtype.ext
  rw [← hp, transcendental_iff.mp hx p hz, map_zero]
  rfl

end WP.NefFoundations.Hyperplane
