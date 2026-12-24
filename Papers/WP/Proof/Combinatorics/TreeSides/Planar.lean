import Papers.WP.Proof.Combinatorics.TreeSides.CutSides
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGenus

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace WP.V5.Stage1.TreeSides
open WP.External WP.RandomGeometry.PlanarCut
variable {n r : ℕ} (D : MulticurveCutData n r)

/-- Choose the actual component of an original edge deletion away from the
original positive-genus root. Its source SideGenus is proved from the
original internal-edge count, not inferred from a schematic tree drawing. -/
theorem planar_side_away_from_root (hc : D.ConnectedWithin Finset.univ) (hv : D.components=r+1)
    (root : Fin D.components) (hzero : ∀ v, v≠root → D.genus v=0) (e : Fin r) :
    ∃ U : Finset (Fin D.components), D.IsSide e U ∧ D.SideGenus U 0 ∧ root ∉ U := by
  classical
  let V := deletedComponent D e (D.edgeVertex (e,0))
  have hV : D.IsSide e V := original_edge_side D hc hv e
  have chooseSide : ∃ U : Finset (Fin D.components), D.IsSide e U ∧ root ∉ U := by
    by_cases hr : root ∈ V
    · exact ⟨Finset.univ \ V,side_complement D e V hV,by simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and,not_not] using hr⟩
    · exact ⟨V,hV,hr⟩
  obtain ⟨U,hU,hr⟩ := chooseSide
  have hsum : (∑ v ∈ U, D.genus v)=0 := Finset.sum_eq_zero (fun v hvU => hzero v (fun he => hr (he ▸ hvU)))
  have hi := internal_card_add_one D hc (fun f => ⟨_,original_edge_side D hc hv f⟩) U hU.2.2.2.1
  refine ⟨U,hU,?_,hr⟩
  unfold MulticurveCutData.SideGenus
  rw [hsum]
  omega

/-- Formal PlanarSide for EVERY original labelled edge is now derived from
the actual tree/root structure. This is the inverse bridge missing from the
preexisting GeneralPlanarOrbit-to-tree direction. -/
theorem all_original_edges_planar (hc : D.ConnectedWithin Finset.univ) (hv : D.components=r+1)
    (root : Fin D.components) (hzero : ∀ v, v≠root → D.genus v=0) :
    ∀ e : Fin r, ∃ S : Finset (Fin n), D.PlanarSide e S := by
  intro e
  obtain ⟨U,hU,hg,_⟩ := planar_side_away_from_root D hc hv root hzero e
  exact ⟨D.cuspSet U,U,hU,hg,rfl⟩

end WP.V5.Stage1.TreeSides
