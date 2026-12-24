import Papers.WP.Proof.External.Classical.ActualCountableConstants

/-! Every finite set of affine coordinates has a countable field of
definition, with room for a prescribed set of scalars. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {E A ι : Type} [Field E] [CommRing A] [Algebra E A]

/-- Control the coefficients of every monomial, relative to an arbitrary
ambient vector space basis. Only countably many scalars are needed. -/
theorem countable_chart_coefficients [CharZero E] [IsAlgClosed E] (b : Module.Basis ι E A)
    {s : Set A} (hs : s.Countable) {t : Set E} (ht : t.Countable) :
    ∃ K : Subfield E, Countable K ∧ IsAlgClosed K ∧ t ⊆ K ∧
      ∀ x ∈ Algebra.adjoin K s, ∀ i, b.repr x i ∈ K := by
  let S : Set E := ⋃ x ∈ (↑(Submonoid.closure s) : Set A), Set.range (b.repr x)
  have hc : S.Countable :=
    (countable_products hs).biUnion fun x _ => (b.repr x).finite_range.countable
  obtain ⟨K, hk, ha, hm⟩ := countable_closed_field (ht.union hc)
  refine ⟨K, hk, ha, fun _ h => hm (.inl h), ?_⟩
  intro x hx i
  change x ∈ (Algebra.adjoin K s).toSubmodule at hx
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    apply hm
    exact .inr (Set.mem_iUnion₂.mpr ⟨x, hx, ⟨i, rfl⟩⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, Finsupp.add_apply]
    exact K.add_mem hx hy
  | smul r x _ hx =>
    rw [Subfield.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact K.mul_mem r.property hx

end WP.NefFoundations.Hyperplane
