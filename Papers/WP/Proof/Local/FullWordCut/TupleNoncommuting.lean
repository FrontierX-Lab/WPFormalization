import Papers.WP.Proof.Local.FullWordCut.Ellipticity
import Papers.WP.Proof.Local.CommonVertex.ActualTuple

/-! The actual noncyclic tuple subgroup has two noncommuting ORIGINAL
entries. This is derived from ordinary CF2 and actual torsion freeness;
it is not an extra hypothesis on the paper tuple. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.FullWordCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleAnnular

theorem noncyclic_tuple_has_noncommuting_entries (Gamma : SurfaceGroup) {j : ℕ}
    (a : Fin j → PSL2) (hΓ : ∀ i, a i ∈ Gamma.val.group)
    (hn : ¬IsCyclic (tupleGeneratedGroup a)) : ∃ i k : Fin j, ¬Commute (a i) (a k) := by
  let : DiscreteTopology (Deck Gamma) := Gamma.property.1
  let : IsCancelSMul (Deck Gamma) ℍ :=
    UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2
  by_contra hNo
  push Not at hNo
  by_cases hAll : ∀ i, a i = 1
  · have he : tupleGeneratedGroup a = ⊥ := by
      apply le_antisymm _ bot_le
      apply (Subgroup.closure_le (⊥ : Subgroup PSL2)).2
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        simp [hAll i]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        simp [hAll i]
    rw [he] at hn
    exact hn inferInstance
  · obtain ⟨i, hi⟩ := not_forall.mp hAll
    obtain ⟨c, hc, hInf, hCent⟩ := WP.V5.ClassicalFuchsian.exists_cyclic_centralizer
      Gamma.val.group (a i) (hΓ i) hi
    have hle : tupleGeneratedGroup a ≤ Subgroup.zpowers c := by
      apply (Subgroup.closure_le (Subgroup.zpowers c)).2
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact (hCent (a k) (hΓ k)).1 (hNo i k)
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact (Subgroup.zpowers c).inv_mem ((hCent (a k) (hΓ k)).1 (hNo i k))
    exact hn (Subgroup.isCyclic_of_le hle)

end WP.V5.Local.FullWordCut
