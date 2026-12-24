import Papers.WP.Proof.External.MulticurveRestrictionGeometry
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGenus

/-! The genus of a reglued vertex of a tree cut is the sum of the genera of
its preimages. This supplies the genus recognition step for a restricted
ancestry path. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open WP.External WP.RandomGeometry.PlanarCut
open Finset
open scoped BigOperators

variable {n r q : ℕ} {D : MulticurveCutData n r}
    {ι : Fin q ↪ Fin r} {E : MulticurveCutData n q}

private lemma deleted_path_in_fibre (R : D.Gluing ι E) {c : Fin E.components}
    {a b : Fin D.components} (ha : R.vertexMap a = c)
    (hpath : Relation.ReflTransGen (D.DeletedAdjacent ι) a b) :
    Relation.ReflTransGen (D.AdjacentWithin (univ.filter (fun v => R.vertexMap v = c))) a b ∧
      R.vertexMap b = c := by
  classical
  induction hpath with
  | refl => exact ⟨.refl, ha⟩
  | @tail b d _ hstep ih =>
    obtain ⟨e, her, hforward | hback⟩ := hstep
    · have hm : R.vertexMap b = R.vertexMap d := by
        rw [← hforward.1, ← hforward.2]
        exact R.deleted_same_vertex e her
      have hd := hm.symm.trans ih.2
      exact ⟨ih.1.tail ⟨mem_filter.mpr ⟨mem_univ _, ih.2⟩,
        mem_filter.mpr ⟨mem_univ _, hd⟩, e, Or.inl hforward⟩, hd⟩
    · have hm : R.vertexMap b = R.vertexMap d := by
        rw [← hback.1, ← hback.2]
        exact (R.deleted_same_vertex e her).symm
      have hd := hm.symm.trans ih.2
      exact ⟨ih.1.tail ⟨mem_filter.mpr ⟨mem_univ _, ih.2⟩,
        mem_filter.mpr ⟨mem_univ _, hd⟩, e, Or.inr hback⟩, hd⟩

open Classical in
/-- Regluing forgotten edges of a tree creates no new genus. The retained
edges have distinct endpoints in the coarser cut. -/
theorem qAncestry_restriction_genus_sum (R : D.Gluing ι E)
    (hc : D.ConnectedWithin univ) (hcuts : ∀ e, ∃ U, D.IsSide e U)
    (hE : ∀ e : Fin q, E.edgeVertex (e, 0) ≠ E.edgeVertex (e, 1))
    (c : Fin E.components) :
    E.genus c = ∑ a ∈ univ.filter (fun a => R.vertexMap a = c), D.genus a := by
  let U := univ.filter (fun a => R.vertexMap a = c)
  have hU : D.ConnectedWithin U := by
    obtain ⟨a, ha⟩ := R.vertex_surjective c
    refine ⟨⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩, ?_⟩
    intro x hx y hy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    exact (deleted_path_in_fibre R hx' (R.fiber_connected x y (hx'.trans hy'.symm))).1
  have hcard := internal_card_add_one D hc hcuts U hU
  have hsame : D.internalEdges U =
      univ.filter (fun e => e ∉ Set.range ι ∧ R.vertexMap (D.edgeVertex (e, 0)) = c) := by
    ext e
    simp only [MulticurveCutData.internalEdges, U, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨?_, h0⟩
      rintro ⟨j, rfl⟩
      apply hE j
      rw [R.edge_eq, R.edge_eq]
      cases R.flip j <;> simp [h0, h1]
    · rintro ⟨he, h0⟩
      exact ⟨h0, (R.deleted_same_vertex e he).symm.trans h0⟩
  have hEuler := R.genus_euler c
  change E.genus c + U.card = (∑ a ∈ U, D.genus a) + _ + 1 at hEuler
  rw [← hsame] at hEuler
  exact Nat.add_right_cancel (by omega : E.genus c + U.card = (∑ a ∈ U, D.genus a) + U.card)

end WP.V5.EndpointCuts
