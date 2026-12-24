import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthPathIndex
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthGluing
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthSkeleton

/-! The coarser cut which retains just the edges of an ancestry prefix
has exactly the ordered path incidence and the original genus root. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open WP.External WP.RandomGeometry.PlanarCut WP.Critical
open scoped BigOperators

private lemma side_mem_of_vertexMap_eq {n r q : ℕ} {D : MulticurveCutData n r}
    {ι : Fin q ↪ Fin r} {E : MulticurveCutData n q} (R : D.Gluing ι E)
    (e : Fin q) (U : Finset (Fin D.components)) (hU : D.IsSide (ι e) U)
    {a b : Fin D.components} (h : R.vertexMap a = R.vertexMap b) : a ∈ U ↔ b ∈ U := by
  have hpath := R.fiber_connected a b h
  clear h
  induction hpath with
  | refl => exact Iff.rfl
  | @tail b d _ hd ih =>
    obtain ⟨j, hj, hforward | hback⟩ := hd
    all_goals
      have hne : j ≠ ι e := fun h => hj ⟨e, h.symm⟩
      have hsame := side_mem_iff_of_ne D (ι e) j U hU hne
    · rw [hforward.1, hforward.2] at hsame
      exact ih.trans hsame
    · rw [hback.1, hback.2] at hsame
      exact ih.trans hsame.symm

/-- Restricting a tree cut to its ordered root-path prefix gives the
ancestry path skeleton. All vertices except the outer root have genus zero. -/
theorem qAncestry_path_gluing_realization {n r s : ℕ} (D : MulticurveCutData n r)
    (root : Fin D.components) {z : Fin D.components} (p : (graph D).Walk root z)
    (ι : Fin (s + 1) ↪ Fin r)
    (hι : ∀ i : Fin (s + 1),
      (D.edgeVertex (ι i, 0) = p.getVert i.val ∧ D.edgeVertex (ι i, 1) = p.getVert (i.val + 1)) ∨
      (D.edgeVertex (ι i, 1) = p.getVert i.val ∧ D.edgeVertex (ι i, 0) = p.getVert (i.val + 1)))
    (hc : D.ConnectedWithin Finset.univ)
    (hcuts : ∀ e, ∃ U, D.IsSide e U ∧ root ∉ U)
    (hgenus : ∀ v, v ≠ root → D.genus v = 0)
    (E : MulticurveCutData n (s + 1)) (R : D.Gluing ι E)
    (hcard : E.components = s + 2)
    (hE : ∀ e : Fin (s + 1), E.edgeVertex (e, 0) ≠ E.edgeVertex (e, 1)) :
    ∃ Q : (qAncestrySkeleton s).Realization E, ∀ v ≠ 0, Q.genus v = 0 := by
  classical
  let V : Fin (s + 2) → Fin E.components := fun i => R.vertexMap (p.getVert i.val)
  have hn (i j : Fin (s + 2)) (hij : i.val < j.val) : V i ≠ V j := by
    intro heq
    let e : Fin (s + 1) := ⟨i.val, by have := j.isLt; omega⟩
    obtain ⟨U, hU, hroot⟩ := hcuts (ι e)
    have hi := qAncestry_path_vertex_side D p ι hι e U hU hroot i.val
      (Nat.lt_succ_iff.mp i.isLt)
    have hj := qAncestry_path_vertex_side D p ι hι e U hU hroot j.val
      (Nat.lt_succ_iff.mp j.isLt)
    have hsame := side_mem_of_vertexMap_eq R e U hU heq
    have hmem := hsame.mpr (hj.mpr hij)
    exact (Nat.lt_irrefl i.val) (hi.mp hmem)
  have hV : Function.Injective V := by
    intro i j he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hh | hh | hh
    · exact (hn i j hh he).elim
    · exact hh
    · exact (hn j i hh he.symm).elim
  let f := Equiv.ofBijective V ((Fintype.bijective_iff_injective_and_card V).mpr
    ⟨hV, by simp [hcard]⟩)
  let S := qAncestrySkeleton s
  have hedges (i : Fin (s + 1)) : ∃ b : Bool, ∀ j : Fin 2,
      E.edgeVertex (i, j) = V (S.edgeVertex (i, if b then j.rev else j)) := by
    rcases hι i with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨R.flip i, fun j => ?_⟩
      rw [R.edge_eq]
      fin_cases j <;> cases R.flip i <;>
        simp [V, S, qAncestrySkeleton, ha, hb, Fin.rev]
    · refine ⟨!(R.flip i), fun j => ?_⟩
      rw [R.edge_eq]
      fin_cases j <;> cases R.flip i <;>
        simp [V, S, qAncestrySkeleton, ha, hb, Fin.rev]
  choose flip hflip using hedges
  let Q : S.Realization E :=
    ⟨f.symm, flip, fun i j => (congrArg f.symm (hflip i j)).trans (f.symm_apply_apply _)⟩
  refine ⟨Q, ?_⟩
  intro v hv
  change E.genus (V v) = 0
  rw [qAncestry_restriction_genus_sum R hc (fun e => ⟨(hcuts e).choose, (hcuts e).choose_spec.1⟩)
    hE]
  apply Finset.sum_eq_zero
  intro a ha
  have ht : R.vertexMap a = V v := (Finset.mem_filter.mp ha).2
  apply hgenus
  intro hroot
  subst a
  have hzero : V 0 = R.vertexMap root := by simp [V]
  exact hv (hV (ht.symm.trans hzero.symm))

end WP.V5.EndpointCuts
