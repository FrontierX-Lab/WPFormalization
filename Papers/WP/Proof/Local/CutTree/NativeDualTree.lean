import Papers.WP.Proof.Local.CutTree.WallDeckAction

/-! The original actual dual-tree and stabilizer package, with all edges and
chambers constructed from the same fixed geodesic cut. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

private theorem positiveChamber_iff_at_point (L : LiftedWall Gamma cut)
    (c : Vertex Gamma cut) {x : ℍ} (hx : x ∈ componentRegion Gamma cut c) :
    positiveChamber Gamma cut L c ↔ 0 < wallValue Gamma cut L x := by
  constructor
  · rintro ⟨y,hy,hpos⟩
    exact (same_wall_sign_of_component Gamma cut L c hy hx).mp hpos
  · exact fun h => ⟨x,hx,h⟩

/-- A wall stabilizer fixes each individual chamber meeting the wall. -/
theorem wallStabilizer_fixes_chamber (hs : IsSimpleCut Gamma cut) (L : LiftedWall Gamma cut)
    (g : Deck Gamma) (hg : g ∈ wallStabilizer Gamma cut L) (c : Vertex Gamma cut)
    (hc : L.val ⊆ frontier (componentRegion Gamma cut c)) :
    componentAction Gamma cut g c = c := by
  let d := componentAction Gamma cut g c
  have hMove := (mem_wallStabilizer_iff_move Gamma cut L g).mp hg
  have hd := moveWall_frontier Gamma cut g L hc
  rw [hMove] at hd
  obtain ⟨x,hx⟩ := componentRegion_nonempty Gamma cut c
  have hxNot : x ∉ L.val := fun h =>
    (mem_cutOpen_iff_wallValue Gamma cut x).mp hx.1 L ((wallValue_eq_zero_iff Gamma cut L x).mpr h)
  have hdx : (g : PSL2) • x ∈ componentRegion Gamma cut d := by
    rw [show d = componentAction Gamma cut g c from rfl,componentRegion_move]
    exact mem_image_of_mem _ hx
  by_contra hn
  apply positiveChamber_ne_of_common_wall Gamma cut hs L (show d ≠ c from hn) hd hc
  exact (positiveChamber_iff_at_point Gamma cut L d hdx).trans
    ((wall_stabilizer_preserves_sign Gamma cut L g hg hxNot).trans
      (positiveChamber_iff_at_point Gamma cut L c hx).symm)

theorem wallStabilizer_eq_edgeStabilizer (hs : IsSimpleCut Gamma cut)
    (L : LiftedWall Gamma cut) {c d : Vertex Gamma cut} (hne : c ≠ d)
    (hc : L.val ⊆ frontier (componentRegion Gamma cut c))
    (hd : L.val ⊆ frontier (componentRegion Gamma cut d)) :
    wallStabilizer Gamma cut L = edgeStabilizer Gamma cut c d := by
  ext g
  constructor
  · intro hg
    exact ⟨(mem_componentStabilizer_iff Gamma cut c g).mpr
        (wallStabilizer_fixes_chamber Gamma cut hs L g hg c hc),
      (mem_componentStabilizer_iff Gamma cut d g).mpr
        (wallStabilizer_fixes_chamber Gamma cut hs L g hg d hd)⟩
  · rintro ⟨hgc,hgd⟩
    have hC := moveWall_frontier Gamma cut g L hc
    have hD := moveWall_frontier Gamma cut g L hd
    rw [(mem_componentStabilizer_iff Gamma cut c g).mp hgc] at hC
    rw [(mem_componentStabilizer_iff Gamma cut d g).mp hgd] at hD
    exact (mem_wallStabilizer_iff_move Gamma cut L g).mpr
      (common_wall_unique Gamma cut hs hne hC hD hc hd)

theorem native_dualGraph_withoutInversions (hs : IsSimpleCut Gamma cut) :
    TreeActions.WithoutInversions (dualGraph Gamma cut) (componentAction Gamma cut) := by
  intro g c d
  rintro ⟨hne,L,hc,hd⟩ ⟨hgc,hgd⟩
  have hC := moveWall_frontier Gamma cut g L hc
  have hD := moveWall_frontier Gamma cut g L hd
  rw [hgc] at hC
  rw [hgd] at hD
  have hEq := common_wall_unique Gamma cut hs hne hD hC hc hd
  have hg := (mem_wallStabilizer_iff_move Gamma cut L g).mpr hEq
  exact hne ((wallStabilizer_fixes_chamber Gamma cut hs L g hg c hc).symm.trans hgc)

theorem native_edge_stabilizer_primitive (hs : IsSimpleCut Gamma cut)
    (c d : Vertex Gamma cut) (he : (dualGraph Gamma cut).Adj c d) :
    ∃ i : Fin m, ∃ g : Deck Gamma,
      edgeStabilizer Gamma cut c d = Subgroup.zpowers (g * (cut i).deck * g⁻¹) := by
  obtain ⟨hne,L,hc,hd⟩ := he
  obtain ⟨i,g,hL⟩ := L.property
  exact ⟨i,g,(wallStabilizer_eq_edgeStabilizer Gamma cut hs L hne hc hd).symm.trans
    (wallStabilizer_eq_primitive_zpowers Gamma cut L i g hL)⟩

theorem native_wall_has_adjacent_edge (hs : IsSimpleCut Gamma cut) (L : LiftedWall Gamma cut) :
    ∃ c d : Vertex Gamma cut, c ≠ d ∧
      L.val ⊆ frontier (componentRegion Gamma cut c) ∧
      L.val ⊆ frontier (componentRegion Gamma cut d) ∧
      wallStabilizer Gamma cut L = edgeStabilizer Gamma cut c d := by
  obtain ⟨c,d,hne,_,_,hc,hd,_⟩ := wall_two_chambers Gamma cut hs L
  exact ⟨c,d,hne,hc,hd,wallStabilizer_eq_edgeStabilizer Gamma cut hs L hne hc hd⟩

end WP.V5.Local.CutTree
