import Papers.WP.Proof.External.Classical.ActualDescentMapInjection

/-! Descent of an affine finite type algebra together with designated
coordinates and scalar constants to a countable algebraically closed subfield. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {E A : Type} [Field E] [CommRing A] [Algebra E A]

theorem chartMap_surjective {K : Subfield E} {S : Subalgebra K A}
    {s : Set A} (hs : Algebra.adjoin E s = ⊤) (h : s ⊆ S) :
    Function.Surjective (chartMap S) := by
  have he : Algebra.adjoin E s ≤ (chartMap S).range := by
    apply Algebra.adjoin_le
    intro x hx
    refine ⟨(1 : E) ⊗ₜ[K] (⟨x, h hx⟩ : S), ?_⟩
    change chartMap S (1 ⊗ₜ[K] (⟨x, h hx⟩ : S)) = x
    rw [chartMap_tmul, one_smul]
  rw [hs] at he
  exact fun x => he (show x ∈ (⊤ : Subalgebra E A) from trivial)

/-- A finite number of distinguished coordinates can be required to descend.
The prescribed countable set of constants may also include values at finitely
many points. Scalar extension then recovers the original algebra bijectively. -/
theorem countable_affine_model [IsAlgClosed E] [CharZero E] [Algebra.FiniteType E A]
    {s : Set A} (hs : s.Finite) {t : Set E} (ht : t.Countable) :
    ∃ K : Subfield E, Countable K ∧ IsAlgClosed K ∧ t ⊆ K ∧
      ∃ S : Subalgebra K A, Algebra.FiniteType K S ∧ s ⊆ S ∧
        Function.Bijective (chartMap S) := by
  obtain ⟨g, hg, hgen⟩ := Subalgebra.fg_def.mp (Algebra.FiniteType.out (R := E) (A := A))
  let b := Module.Free.chooseBasis E A
  obtain ⟨K, hk, ha, htk, hb⟩ := countable_chart_coefficients b (hg.union hs).countable ht
  refine ⟨K, hk, ha, htk, Algebra.adjoin K (g ∪ s),
    Algebra.FiniteType.adjoin_of_finite (hg.union hs),
    fun x hx => Algebra.subset_adjoin (.inr hx), chartMap_injective b hb, ?_⟩
  exact chartMap_surjective hgen fun x hx => Algebra.subset_adjoin (.inl hx)

end WP.NefFoundations.Hyperplane
