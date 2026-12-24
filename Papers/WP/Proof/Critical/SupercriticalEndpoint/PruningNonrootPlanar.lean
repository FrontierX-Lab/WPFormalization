import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNonrootGluing
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthGluing
import Papers.WP.Proof.Combinatorics.TreeSides.CutSides

/-! A single additional cut over a nonroot component of a planar cut tree
has an actual planar side in the refined cut. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open WP.External WP.RandomGeometry.PlanarCut WP.V5.Stage1.TreeSides Finset

theorem qPruning_forgotten_edge_planar {n r : ℕ} {D : MulticurveCutData n (r + 1)}
    {E : MulticurveCutData n r} {ι : Fin r ↪ Fin (r + 1)} (R : D.Gluing ι E)
    (e : Fin (r + 1)) (he : ∀ j, j ∉ Set.range ι ↔ j = e)
    (hD : D.ConnectedWithin univ) (hE : E.ConnectedWithin univ)
    (hcuts : ∀ i, ∃ U, E.IsSide i U) (root : Fin E.components)
    (hgen : ∀ c, c ≠ root → E.genus c = 0) (haway : R.vertexMap (D.edgeVertex (e, 0)) ≠ root) :
    ∃ S, D.PlanarSide e S := by
  classical
  have hends : D.edgeVertex (e, 0) ≠ D.edgeVertex (e, 1) := by
    intro hloop
    have hg := qPruning_single_gluing_loop_genus R e he hloop
    rw [hgen _ haway] at hg
    omega
  have hcard : D.components = (r + 1) + 1 :=
    (qPruning_single_gluing_components_add_one R e he hends).trans
      (congrArg (fun k : ℕ => k + 1) (components_eq_edges_add_one E hE hcuts))
  have hcutsD (i : Fin (r + 1)) : ∃ U, D.IsSide i U :=
    ⟨_, original_edge_side D hD hcard i⟩
  obtain ⟨z, hz⟩ := R.vertex_surjective root
  let K := univ.filter (fun a => R.vertexMap a = root)
  have hcardK : K.card = 1 :=
    qPruning_single_gluing_unaffected_fibre_card R e he haway.symm
  have hzK : z ∈ K := mem_filter.mpr ⟨mem_univ _, hz⟩
  have hgenD (a : Fin D.components) (ha : a ≠ z) : D.genus a = 0 := by
    have hamap : R.vertexMap a ≠ root := by
      intro ha'
      exact ha (card_le_one.mp hcardK.le a (mem_filter.mpr ⟨mem_univ _, ha'⟩) z hzK)
    have hsum := qAncestry_restriction_genus_sum R hD hcutsD (endpoints_ne E hcuts)
      (R.vertexMap a)
    rw [hgen _ hamap] at hsum
    exact sum_eq_zero_iff.mp hsum.symm a (mem_filter.mpr ⟨mem_univ _, rfl⟩)
  obtain ⟨V, hV⟩ := hcutsD e
  obtain ⟨U, hU, hzU⟩ : ∃ U, D.IsSide e U ∧ z ∉ U := by
    by_cases hzV : z ∈ V
    · exact ⟨univ \ V, side_complement D e V hV, fun h => (mem_sdiff.mp h).2 hzV⟩
    · exact ⟨V, hV, hzV⟩
  refine ⟨D.cuspSet U, U, hU, ?_, rfl⟩
  have hsum : (∑ a ∈ U, D.genus a) = 0 :=
    sum_eq_zero fun a ha => hgenD a (fun h => hzU (h ▸ ha))
  have hi := internal_card_add_one D hD hcutsD U hU.2.2.2.1
  simp only [MulticurveCutData.SideGenus, hsum, zero_add, add_zero, hi]

end WP.V5.EndpointCuts
