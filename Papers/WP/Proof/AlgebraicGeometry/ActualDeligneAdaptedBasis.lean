import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetExactness

/-! Linear independence and spanning for lifts of the actual jet columns. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

namespace Jets

variable {R A B W : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [AddCommGroup W] [Module R W]
    (U : Submodule R A) (V : Submodule R B) (i : A →ₐ[R] B) (l : B →ₗ[R] W)
    {r d : ℕ} (x : Fin r → A) (y : Fin (r + d) → B) (z : Fin d → W)
    (old : ∀ j, y (Fin.castAdd d j) = i (x j))
    (zero : ∀ j : Fin r, l (y (Fin.castAdd d j)) = 0)
    (new : ∀ j : Fin d, l (y (Fin.natAdd r j)) = z j)

include old zero new in
theorem extended_independent (hi : Function.Injective i)
    (hx : LinearIndependent R x) (hz : LinearIndependent R z) :
    LinearIndependent R y := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_add] at hc
  have he := congrArg l hc
  simp only [map_add, map_sum, map_smul, zero, new, smul_zero, Finset.sum_const_zero,
    zero_add, map_zero] at he
  have hn := Fintype.linearIndependent_iff.mp hz (fun j => c (Fin.natAdd r j)) he
  simp only [hn, zero_smul, Finset.sum_const_zero, add_zero, old] at hc
  have ht : ∑ j : Fin r, c (Fin.castAdd d j) • x j = 0 := by
    apply hi
    simpa only [map_sum, map_smul, map_zero] using hc
  exact Fin.addCases (Fintype.linearIndependent_iff.mp hx _ ht) hn

include old new in
theorem extended_span (hx : Submodule.span R (Set.range x) = U)
    (hz : Submodule.span R (Set.range z) = ⊤) (hy : ∀ j, y j ∈ V)
    (recover : Recovers U V i l) :
    Submodule.span R (Set.range y) = V := by
  refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hy)) ?_
  intro b hb
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (show l b ∈ Submodule.span R (Set.range z) by rw [hz]; trivial)
  let a := ∑ j : Fin d, c j • y (Fin.natAdd r j)
  have ha : a ∈ V := V.sum_mem fun j _ => V.smul_mem _ (hy _)
  have hl : l (b - a) = 0 := by
    rw [map_sub, sub_eq_zero]
    simpa only [a, map_sum, map_smul, new] using hc.symm
  obtain ⟨u, hu, he⟩ := recover _ (V.sub_mem hb ha) hl
  rw [← hx, Submodule.mem_span_range_iff_exists_fun] at hu
  obtain ⟨f,rfl⟩ := hu
  rw [← sub_add_cancel b a, ← he, map_sum]
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro j _
    rw [map_smul, ← old]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  · apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

end Jets

end WP.AlgebraicGeometry.MarkedCurves.Deligne
