import Papers.WP.Proof.External.MulticurveRestrictionGeometry

/-! Exact fibres when a cut is restricted by forgetting a single edge. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open WP.External Finset
open scoped BigOperators

variable {n r q : ℕ} {D : MulticurveCutData n r} {E : MulticurveCutData n q}
    {ι : Fin q ↪ Fin r} (R : D.Gluing ι E) (e : Fin r)
    (he : ∀ j, j ∉ Set.range ι ↔ j = e)

include he in
private lemma one_edge_reachable {a b : Fin D.components}
    (p : Relation.ReflTransGen (D.DeletedAdjacent ι) a b) :
    a = b ∨
      (a = D.edgeVertex (e, 0) ∨ a = D.edgeVertex (e, 1)) ∧
      (b = D.edgeVertex (e, 0) ∨ b = D.edgeVertex (e, 1)) := by
  induction p with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    obtain ⟨j, hj, hdir⟩ := hstep
    have hj' := (he j).mp hj
    subst j
    rcases hdir with h | h
    · exact Or.inr ⟨ih.elim (fun hh => Or.inl (hh.trans h.1.symm)) And.left,
        Or.inr h.2.symm⟩
    · exact Or.inr ⟨ih.elim (fun hh => Or.inr (hh.trans h.1.symm)) And.left,
        Or.inl h.2.symm⟩

include he in
/-- The affected fibre of a single-edge gluing consists of exactly its
incident vertices. It has one vertex in the loop case and two otherwise. -/
theorem qPruning_single_gluing_fibre :
    univ.filter (fun a => R.vertexMap a = R.vertexMap (D.edgeVertex (e, 0))) =
      {D.edgeVertex (e, 0), D.edgeVertex (e, 1)} := by
  have hpair := R.deleted_same_vertex e ((he e).mpr rfl)
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro ha
    exact (one_edge_reachable e he (R.fiber_connected _ _ ha)).elim Or.inl And.left
  · rintro (rfl | rfl)
    · rfl
    · exact hpair.symm

include he in
theorem qPruning_single_gluing_unaffected_fibre_card {c : Fin E.components}
    (hc : c ≠ R.vertexMap (D.edgeVertex (e, 0))) :
    (univ.filter (fun a => R.vertexMap a = c)).card = 1 := by
  obtain ⟨b, hb⟩ := R.vertex_surjective c
  have h : univ.filter (fun a => R.vertexMap a = c) = {b} := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun ha => ?_, fun hh => hh.symm ▸ hb⟩
    rcases one_edge_reachable e he (R.fiber_connected a b (ha.trans hb.symm)) with hh | hpair
    · exact hh
    · have hei := R.deleted_same_vertex e ((he e).mpr rfl)
      exact (hc (hpair.1.elim (fun h => ha.symm.trans (congrArg R.vertexMap h))
        (fun h => ha.symm.trans ((congrArg R.vertexMap h).trans hei.symm)))).elim
  rw [h, card_singleton]

include R he in
/-- Regluing distinct endpoints reduces the total number of vertices by
one. This uses connectedness of the actual fibres, including the unaffected ones. -/
theorem qPruning_single_gluing_components_add_one
    (hne : D.edgeVertex (e, 0) ≠ D.edgeVertex (e, 1)) :
    D.components = E.components + 1 := by
  classical
  let c := R.vertexMap (D.edgeVertex (e, 0))
  have hcard (b : Fin E.components) :
      (univ.filter (fun a => R.vertexMap a = b)).card = 1 + (if b = c then 1 else 0) := by
    by_cases hb : b = c
    · simp only [hb, c, qPruning_single_gluing_fibre R e he]
      simp [hne]
    · rw [qPruning_single_gluing_unaffected_fibre_card R e he hb, ite_eq_right hb, add_zero]
  have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin D.components)))
    (t := (univ : Finset (Fin E.components))) (f := R.vertexMap) (fun _ _ => mem_univ _)
  simpa [hcard, sum_add_distrib] using hsum

include he in
/-- In the loop case the whole coarse fibre is its original vertex and
the orientable gluing Euler identity adds exactly one to its genus. -/
theorem qPruning_single_gluing_loop_genus
    (hloop : D.edgeVertex (e, 0) = D.edgeVertex (e, 1)) :
    E.genus (R.vertexMap (D.edgeVertex (e, 0))) = D.genus (D.edgeVertex (e, 0)) + 1 := by
  classical
  let a := D.edgeVertex (e, 0)
  have hF : univ.filter (fun v => R.vertexMap v = R.vertexMap a) = {a} := by
    simpa [a, hloop] using qPruning_single_gluing_fibre R e he
  have hE : univ.filter (fun j => j ∉ Set.range ι ∧
      R.vertexMap (D.edgeVertex (j, 0)) = R.vertexMap a) = {e} := by
    ext j
    rw [mem_filter, mem_singleton]
    simp only [mem_univ, true_and, he]
    refine ⟨And.left, fun h => ?_⟩
    subst j
    exact ⟨rfl, rfl⟩
  have h := R.genus_euler (R.vertexMap a)
  rw [hF, hE, sum_singleton, card_singleton, card_singleton] at h
  change E.genus (R.vertexMap a) = D.genus a + 1
  omega

include he in
/-- A map constant on the two ends of the forgotten edge factors through
the vertex map of the gluing. -/
theorem qPruning_single_gluing_factor {α : Type*} (m : Fin D.components → α)
    (hm : m (D.edgeVertex (e, 0)) = m (D.edgeVertex (e, 1))) :
    ∃ p : Fin E.components → α, ∀ a, m a = p (R.vertexMap a) := by
  have hmap {a b : Fin D.components} (hab : R.vertexMap a = R.vertexMap b) : m a = m b := by
    rcases one_edge_reachable e he (R.fiber_connected a b hab) with h | ⟨ha, hb⟩
    · rw [h]
    · rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;>
        first | rfl | exact hm | exact hm.symm
  exact ⟨fun c => (m ((R.vertex_surjective c).choose)), fun a =>
    hmap ((R.vertex_surjective (R.vertexMap a)).choose_spec.symm)⟩

end WP.V5.EndpointCuts
