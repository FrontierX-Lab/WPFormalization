import Papers.WP.Proof.External.Classical.ActualCountableAffineModel

/-! Independent coefficients in an uncountable extension of a countable field. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations.Hyperplane

/-- A transcendence basis over a countable field in an uncountable field is
large enough for every countable tuple. -/
theorem independent_scalars (K E ι : Type) [Field K] [Countable K] [Field E]
    [Algebra K E] [Uncountable E] [Countable ι] :
    ∃ t : ι → E, AlgebraicIndependent K t := by
  obtain ⟨J, x, hx⟩ := exists_isTranscendenceBasis' K E
  have hj : Infinite J := by
    constructor
    intro hf
    let R := Algebra.adjoin K (Set.range x)
    let _ : Countable R := hx.1.aevalEquiv.surjective.countable
    let _ : Algebra.IsAlgebraic R E := hx.isAlgebraic
    apply Uncountable.not_countable (α := E)
    apply Set.countable_univ_iff.mp
    exact (Algebraic.countable R E).mono fun y _ => Algebra.IsAlgebraic.isAlgebraic y
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let g := Infinite.natEmbedding J
  exact ⟨x ∘ g ∘ f, hx.1.comp (g ∘ f) (g.injective.comp hf)⟩

end WP.NefFoundations.Hyperplane
