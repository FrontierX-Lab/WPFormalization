import Papers.WP.Proof.Local.CutTree.WallGerms
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The actual geometric dual graph is connected, and each edge is a bridge
separated by its own whole lifted geodesic. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane Classical

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

private theorem region_same_at_point {c d : Vertex Gamma cut} {x : ℍ}
    (hc : x ∈ componentRegion Gamma cut c) (hd : x ∈ componentRegion Gamma cut d) : c = d :=
  hc.2.symm.trans hd.2

private theorem frontier_component_is_neighbor (L : LiftedWall Gamma cut)
    (c d e : Vertex Gamma cut) (hf : L.val ⊆ frontier (componentRegion Gamma cut e))
    {x : ℍ} (hx : x ∈ L.val) (U : Set ℍ) (hU : IsOpen U) (hxU : x ∈ U)
    (hCov : U ⊆ L.val ∪ componentRegion Gamma cut c ∪ componentRegion Gamma cut d) :
    e = c ∨ e = d := by
  obtain ⟨y,hyU,hyE⟩ :=
    mem_closure_iff_nhds.mp (frontier_subset_closure (hf hx)) U (hU.mem_nhds hxU)
  rcases hCov hyU with (hy | hy) | hy
  · exact False.elim (((mem_cutOpen_iff_wallValue Gamma cut y).mp hyE.1 L)
      ((wallValue_eq_zero_iff Gamma cut L y).mpr hy))
  · exact Or.inl (region_same_at_point Gamma cut hyE hy)
  · exact Or.inr (region_same_at_point Gamma cut hyE hy)

def positiveChamber (L : LiftedWall Gamma cut) (c : Vertex Gamma cut) : Prop :=
  ∃ x ∈ componentRegion Gamma cut c, 0 < wallValue Gamma cut L x

private theorem closure_component_side (L : LiftedWall Gamma cut) (c : Vertex Gamma cut)
    (x : ℍ) (hx : x ∈ closure (componentRegion Gamma cut c)) :
    (positiveChamber Gamma cut L c → 0 ≤ wallValue Gamma cut L x) ∧
      (¬ positiveChamber Gamma cut L c → wallValue Gamma cut L x ≤ 0) := by
  constructor
  · rintro ⟨p,hp,hpos⟩
    exact closure_component_wallValue_nonneg Gamma cut L c hp hpos hx
  · intro hn
    obtain ⟨p,hp⟩ := componentRegion_nonempty Gamma cut c
    have hp0 := (mem_cutOpen_iff_wallValue Gamma cut p).mp hp.1 L
    exact closure_component_wallValue_nonpos Gamma cut L c hp
      (lt_of_le_of_ne (le_of_not_gt (fun h => hn ⟨p,hp,h⟩)) hp0) hx

theorem positiveChamber_ne_of_common_wall
    (hs : IsSimpleCut Gamma cut) (L : LiftedWall Gamma cut)
    {c d : Vertex Gamma cut} (hne : c ≠ d)
    (hc : L.val ⊆ frontier (componentRegion Gamma cut c))
    (hd : L.val ⊆ frontier (componentRegion Gamma cut d)) :
    ¬ (positiveChamber Gamma cut L c ↔ positiveChamber Gamma cut L d) := by
  obtain ⟨a,b,hab,ha,hnb,_,_,hg⟩ := wall_two_chambers Gamma cut hs L
  obtain ⟨u,_,hu⟩ := native_lifted_wall_isLine Gamma cut L
  have hLx : u 0 ∈ L.val := hu.subset (mem_range_self 0)
  obtain ⟨U,hU,hxU,hCov⟩ := hg (u 0) hLx
  have hc' := frontier_component_is_neighbor Gamma cut L a b c hc hLx U hU hxU hCov
  have hd' := frontier_component_is_neighbor Gamma cut L a b d hd hLx U hU hxU hCov
  have hna : ¬ positiveChamber Gamma cut L b := by
    obtain ⟨q,hq,hneg⟩ := hnb
    rintro ⟨p,hp,hpos⟩
    exact hneg.not_gt ((same_wall_sign_of_component Gamma cut L b hp hq).mp hpos)
  rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
  · exact (hne rfl).elim
  · exact fun h => hna (h.mp ha)
  · exact fun h => hna (h.mpr ha)
  · exact (hne rfl).elim

private theorem positiveChamber_same_for_other_wall
    (hs : IsSimpleCut Gamma cut) {L M : LiftedWall Gamma cut} (hLM : L ≠ M)
    {c d : Vertex Gamma cut} (hc : M.val ⊆ frontier (componentRegion Gamma cut c))
    (hd : M.val ⊆ frontier (componentRegion Gamma cut d)) :
    (positiveChamber Gamma cut L c ↔ positiveChamber Gamma cut L d) := by
  obtain ⟨a,_,ha⟩ := native_lifted_wall_isLine Gamma cut M
  have hx : a 0 ∈ M.val := ha.subset (mem_range_self 0)
  have hne : wallValue Gamma cut L (a 0) ≠ 0 := fun he =>
    Set.disjoint_left.mp (native_lifted_walls_disjoint Gamma cut hs hLM)
      ((wallValue_eq_zero_iff Gamma cut L _).mp he) hx
  have hC := closure_component_side Gamma cut L c _ (frontier_subset_closure (hc hx))
  have hD := closure_component_side Gamma cut L d _ (frontier_subset_closure (hd hx))
  constructor
  · intro h
    by_contra hn
    exact hne (le_antisymm (hD.2 hn) (hC.1 h))
  · intro h
    by_contra hn
    exact hne (le_antisymm (hC.2 hn) (hD.1 h))

private theorem unordered_neighbors_eq (hs : IsSimpleCut Gamma cut)
    (L : LiftedWall Gamma cut) {c d e f : Vertex Gamma cut}
    (hcd : c ≠ d) (hef : e ≠ f)
    (hc : L.val ⊆ frontier (componentRegion Gamma cut c))
    (hd : L.val ⊆ frontier (componentRegion Gamma cut d))
    (he : L.val ⊆ frontier (componentRegion Gamma cut e))
    (hf : L.val ⊆ frontier (componentRegion Gamma cut f)) : s(c,d) = s(e,f) := by
  obtain ⟨a,b,_,_,_,_,_,hg⟩ := wall_two_chambers Gamma cut hs L
  obtain ⟨u,_,hu⟩ := native_lifted_wall_isLine Gamma cut L
  have hLx : u 0 ∈ L.val := hu.subset (mem_range_self 0)
  obtain ⟨U,hU,hxU,hCov⟩ := hg (u 0) hLx
  have hN (v : Vertex Gamma cut) (hv : L.val ⊆ frontier (componentRegion Gamma cut v)) :=
    frontier_component_is_neighbor Gamma cut L a b v hv hLx U hU hxU hCov
  have hP {v w : Vertex Gamma cut} (hn : v ≠ w)
      (hv : L.val ⊆ frontier (componentRegion Gamma cut v))
      (hw : L.val ⊆ frontier (componentRegion Gamma cut w)) : s(v,w) = s(a,b) := by
    rcases hN v hv with rfl | rfl <;> rcases hN w hw with rfl | rfl
    · exact (hn rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hn rfl).elim
  exact (hP hcd hc hd).trans (hP hef he hf).symm

/-- Two distinct chambers share at most one original lifted wall. -/
theorem common_wall_unique (hs : IsSimpleCut Gamma cut) {L M : LiftedWall Gamma cut}
    {c d : Vertex Gamma cut} (hne : c ≠ d)
    (hcL : L.val ⊆ frontier (componentRegion Gamma cut c))
    (hdL : L.val ⊆ frontier (componentRegion Gamma cut d))
    (hcM : M.val ⊆ frontier (componentRegion Gamma cut c))
    (hdM : M.val ⊆ frontier (componentRegion Gamma cut d)) : L = M := by
  by_contra hLM
  exact positiveChamber_ne_of_common_wall Gamma cut hs L hne hcL hdL
    (positiveChamber_same_for_other_wall Gamma cut hs hLM hcM hdM)

theorem native_dualGraph_isAcyclic (hs : IsSimpleCut Gamma cut) :
    (dualGraph Gamma cut).IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  rintro c d ⟨hne,L,hc,hd⟩
  change ¬ ((dualGraph Gamma cut).deleteEdges {s(c,d)}).Reachable c d
  intro h
  have hp {u v : Vertex Gamma cut}
      (hv : ((dualGraph Gamma cut).deleteEdges {s(c,d)}).Reachable u v) :
      positiveChamber Gamma cut L u ↔ positiveChamber Gamma cut L v := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => exact Iff.rfl
    | tail _ hadj ih =>
      apply ih.trans
      obtain ⟨⟨hn,M,hu,hv⟩,hno⟩ := SimpleGraph.deleteEdges_adj.mp hadj
      apply positiveChamber_same_for_other_wall Gamma cut hs _ hu hv
      intro he
      subst M
      exact hno (unordered_neighbors_eq Gamma cut hs L hn hne hu hv hc hd)
  exact positiveChamber_ne_of_common_wall Gamma cut hs L hne hc hd (hp h)

private def reachRegion (c : Vertex Gamma cut) : Set ℍ :=
  {x | (∃ d, (dualGraph Gamma cut).Reachable c d ∧ x ∈ componentRegion Gamma cut d) ∨
    ∃ L : LiftedWall Gamma cut, x ∈ L.val ∧ ∃ d,
      (dualGraph Gamma cut).Reachable c d ∧ L.val ⊆ frontier (componentRegion Gamma cut d)}

private theorem mem_reachRegion_iff_of_component (c d : Vertex Gamma cut) {x : ℍ}
    (hx : x ∈ componentRegion Gamma cut d) :
    x ∈ reachRegion Gamma cut c ↔ (dualGraph Gamma cut).Reachable c d := by
  constructor
  · rintro (⟨e,he,hxE⟩ | ⟨L,hL,_,_,_⟩)
    · exact region_same_at_point Gamma cut hxE hx ▸ he
    · exact False.elim (((mem_cutOpen_iff_wallValue Gamma cut x).mp hx.1 L)
        ((wallValue_eq_zero_iff Gamma cut L x).mpr hL))
  · exact fun h => Or.inl ⟨d,h,hx⟩

private theorem mem_reachRegion_iff_of_wall (hs : IsSimpleCut Gamma cut) (c a b : Vertex Gamma cut)
    (L : LiftedWall Gamma cut) (hne : a ≠ b)
    (ha : L.val ⊆ frontier (componentRegion Gamma cut a))
    (hb : L.val ⊆ frontier (componentRegion Gamma cut b))
    {x y : ℍ} (hx : x ∈ L.val) (hy : y ∈ L.val)
    (U : Set ℍ) (hU : IsOpen U) (hxU : x ∈ U)
    (hCov : U ⊆ L.val ∪ componentRegion Gamma cut a ∪ componentRegion Gamma cut b) :
    y ∈ reachRegion Gamma cut c ↔ (dualGraph Gamma cut).Reachable c a := by
  have hab : (dualGraph Gamma cut).Adj a b := ⟨hne,L,ha,hb⟩
  constructor
  · rintro (⟨d,_,hyD⟩ | ⟨M,hyM,d,hd,hdF⟩)
    · exact False.elim (((mem_cutOpen_iff_wallValue Gamma cut y).mp hyD.1 L)
        ((wallValue_eq_zero_iff Gamma cut L _).mpr hy))
    · have heq : M = L := by
        by_contra hne
        exact Set.disjoint_left.mp (native_lifted_walls_disjoint Gamma cut hs hne) hyM hy
      subst M
      rcases frontier_component_is_neighbor Gamma cut L a b d hdF hx U hU hxU hCov with rfl | rfl
      · exact hd
      · exact hd.trans hab.symm.reachable
  · exact fun h => Or.inr ⟨L,hy,a,h,ha⟩

private theorem reachRegion_locally_constant (hs : IsSimpleCut Gamma cut) (c : Vertex Gamma cut)
    (x : ℍ) : ∃ U : Set ℍ, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, y ∈ reachRegion Gamma cut c ↔ x ∈ reachRegion Gamma cut c := by
  by_cases hx : x ∈ cutOpen Gamma cut
  · let d := ConnectedComponents.mk (⟨x,hx⟩ : CutPoint Gamma cut)
    have hxD : x ∈ componentRegion Gamma cut d := ⟨hx,rfl⟩
    exact ⟨componentRegion Gamma cut d,componentRegion_isOpen Gamma cut d,hxD,
      fun y hy => (mem_reachRegion_iff_of_component Gamma cut c d hy).trans
        (mem_reachRegion_iff_of_component Gamma cut c d hxD).symm⟩
  · have hCut : x ∈ projection Gamma ⁻¹' downstairsCut Gamma cut := by
      change ¬ x ∉ projection Gamma ⁻¹' downstairsCut Gamma cut at hx
      exact not_not.mp hx
    obtain ⟨L,hxL⟩ := mem_iUnion.mp ((preimage_downstairsCut_eq_liftedWalls Gamma cut).subset hCut)
    obtain ⟨a,b,hn,_,_,ha,hb,hg⟩ := wall_two_chambers Gamma cut hs L
    obtain ⟨U,hU,hxU,hCov⟩ := hg x hxL
    have hAt {y : ℍ} (hy : y ∈ L.val) :=
      mem_reachRegion_iff_of_wall Gamma cut hs c a b L hn ha hb hxL hy U hU hxU hCov
    refine ⟨U,hU,hxU,fun y hy => ?_⟩
    rw [hAt hxL]
    rcases hCov hy with (hL | ha') | hb'
    · exact hAt hL
    · exact mem_reachRegion_iff_of_component Gamma cut c a ha'
    · have hab : (dualGraph Gamma cut).Adj a b := ⟨hn,L,ha,hb⟩
      exact (mem_reachRegion_iff_of_component Gamma cut c b hb').trans
        ⟨fun h => h.trans hab.symm.reachable, fun h => h.trans hab.reachable⟩

private theorem reachRegion_eq_univ (hs : IsSimpleCut Gamma cut) (c : Vertex Gamma cut) :
    reachRegion Gamma cut c = univ := by
  have hOpen : IsOpen (reachRegion Gamma cut c) := isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨U,hU,hxU,h⟩ := reachRegion_locally_constant Gamma cut hs c x
    exact Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy => (h y hy).mpr hx)
  have hClosed : IsClosed (reachRegion Gamma cut c) := isOpen_compl_iff.mp <|
    isOpen_iff_mem_nhds.mpr fun x hx => by
      obtain ⟨U,hU,hxU,h⟩ := reachRegion_locally_constant Gamma cut hs c x
      exact Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy hh => hx ((h y hy).mp hh))
  obtain ⟨x,hx⟩ := componentRegion_nonempty Gamma cut c
  exact (show IsClopen (reachRegion Gamma cut c) from ⟨hClosed,hOpen⟩).eq_univ
    ⟨x,(mem_reachRegion_iff_of_component Gamma cut c c hx).mpr .rfl⟩

theorem native_dualGraph_connected (hs : IsSimpleCut Gamma cut) :
    (dualGraph Gamma cut).Connected := by
  have : Nonempty (Vertex Gamma cut) := by
    let x : ℍ := UpperHalfPlane.I
    by_cases hx : x ∈ cutOpen Gamma cut
    · exact ⟨ConnectedComponents.mk (⟨x,hx⟩ : CutPoint Gamma cut)⟩
    · have hCut : x ∈ projection Gamma ⁻¹' downstairsCut Gamma cut := by
        change ¬ x ∉ projection Gamma ⁻¹' downstairsCut Gamma cut at hx
        exact not_not.mp hx
      obtain ⟨L,_⟩ := mem_iUnion.mp ((preimage_downstairsCut_eq_liftedWalls Gamma cut).subset hCut)
      obtain ⟨a,_,_⟩ := wall_two_chambers Gamma cut hs L
      exact ⟨a⟩
  refine ⟨fun c d => ?_⟩
  obtain ⟨x,hx⟩ := componentRegion_nonempty Gamma cut d
  apply (mem_reachRegion_iff_of_component Gamma cut c d hx).mp
  rw [reachRegion_eq_univ Gamma cut hs c]
  exact mem_univ _

theorem native_dualGraph_isTree (hs : IsSimpleCut Gamma cut) :
    (dualGraph Gamma cut).IsTree :=
  ⟨native_dualGraph_connected Gamma cut hs,native_dualGraph_isAcyclic Gamma cut hs⟩

end WP.V5.Local.CutTree
