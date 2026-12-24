import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.BoundaryGraphCycle
import Papers.WP.Proof.External.ShortLoopStraighteningGeometry

/-! A cycle of the finite native frontier graph is a simple loop in its actual carrier. -/

noncomputable section

open Set unitInterval
open scoped Graph

namespace WP.V5.Stage1.FGCore

open WP.Topology.RationalNativeGraph WP.External.ShortLoopStraighteningGeometry

variable {X V J : Type} [TopologicalSpace X]

private theorem path_trans_range_subset {a b c : X} (p : Path a b) (q : Path b c) :
    range (p.trans q) ⊆ range p ∪ range q := by
  rintro _ ⟨t,rfl⟩
  rw [Path.trans_apply]
  split_ifs
  · exact Or.inl (mem_range_self _)
  · exact Or.inr (mem_range_self _)

private theorem path_trans_same_lower {a b c : X} {p : Path a b} {q : Path b c}
    (hp : Function.Injective p) {s t : I} (hs : (s : ℝ) ≤ 1 / 2) (ht : (t : ℝ) ≤ 1 / 2)
    (he : (p.trans q) s = (p.trans q) t) : s = t := by
  rw [Path.trans_apply,Path.trans_apply,dite_eq_left hs,dite_eq_left ht] at he
  have hn := congrArg Subtype.val (hp he)
  exact Subtype.ext (by dsimp at hn; linarith)

private theorem path_trans_same_upper {a b c : X} {p : Path a b} {q : Path b c}
    (hq : Function.Injective q) {s t : I} (hs : ¬ (s : ℝ) ≤ 1 / 2) (ht : ¬ (t : ℝ) ≤ 1 / 2)
    (he : (p.trans q) s = (p.trans q) t) : s = t := by
  rw [Path.trans_apply,Path.trans_apply,dite_eq_right hs,dite_eq_right ht] at he
  have hn := congrArg Subtype.val (hq he)
  exact Subtype.ext (by dsimp at hn; linarith)

private theorem path_trans_mixed {a b c : X} {p : Path a b} {q : Path b c}
    (hq : Function.Injective q) {s t : I} (hs : (s : ℝ) ≤ 1 / 2) (ht : ¬ (t : ℝ) ≤ 1 / 2)
    (hMeet : ∀ z ∈ range p, z ∈ range q → z = b ∨ z = c)
    (he : (p.trans q) s = (p.trans q) t) : t = 1 := by
  rw [Path.trans_apply,Path.trans_apply,dite_eq_left hs,dite_eq_right ht] at he
  have h := hMeet _ (mem_range_self _) ⟨_,he.symm⟩
  rcases h with h | h
  · have hb := congrArg Subtype.val (hq (he.symm.trans (h.trans q.source.symm)))
    dsimp at hb
    exact False.elim (ht (by linarith))
  · have hc := congrArg Subtype.val (hq (he.symm.trans (h.trans q.target.symm)))
    apply Subtype.ext
    change (t : ℝ) = 1
    dsimp at hc
    linarith

private theorem path_trans_injective {a b c : X} {p : Path a b} {q : Path b c}
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hMeet : ∀ z ∈ range p, z ∈ range q → z = b) : Function.Injective (p.trans q) := by
  intro s t he
  have mixed (u v : I) (hu : (u : ℝ) ≤ 1 / 2) (hv : ¬ (v : ℝ) ≤ 1 / 2)
      (h : (p.trans q) u = (p.trans q) v) : False := by
    rw [Path.trans_apply,Path.trans_apply,dite_eq_left hu,dite_eq_right hv] at h
    have hB := hMeet _ (mem_range_self _) ⟨_,h.symm⟩
    have hb := congrArg Subtype.val (hq (h.symm.trans (hB.trans q.source.symm)))
    dsimp at hb
    exact hv (by linarith)
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · exact path_trans_same_lower hp hs ht he
  · exact False.elim (mixed s t hs ht he)
  · exact False.elim (mixed t s ht hs he.symm)
  · exact path_trans_same_upper hq hs ht he

private theorem path_trans_simple {a b : X} {p : Path a b} {q : Path b a}
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hMeet : ∀ z ∈ range p, z ∈ range q → z = b ∨ z = a) :
    InjOn (p.trans q) (Ico (0 : I) 1) := by
  intro s hs t ht he
  by_cases hs' : (s : ℝ) ≤ 1 / 2 <;> by_cases ht' : (t : ℝ) ≤ 1 / 2
  · exact path_trans_same_lower hp hs' ht' he
  · exact False.elim (ne_of_lt ht.2 (path_trans_mixed hq hs' ht' hMeet he))
  · exact False.elim (ne_of_lt hs.2 (path_trans_mixed hq ht' hs' hMeet he.symm))
  · exact path_trans_same_upper hq hs' ht' he

private theorem boundary_edge_path (d : Data X V J) (hEdge : ∀ j, Function.Injective (d.arc j))
    {j : J} {a b : V} (h : (boundaryIncidenceGraph d).IsLink j a b) :
    ∃ p : Path (d.vertex a) (d.vertex b), Function.Injective p ∧ range p ⊆ range (d.arc j) := by
  have h0 : d.arc j 0 = d.vertex (start d j) := (d.endpoints j).1.choose_spec.symm
  have h1 : d.arc j 1 = d.vertex (finish d j) := (d.endpoints j).2.choose_spec.symm
  let p : Path (d.vertex (start d j)) (d.vertex (finish d j)) :=
    ⟨⟨d.arc j,d.arc_continuous j⟩,h0,h1⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨p,hEdge j,subset_rfl⟩
  · refine ⟨p.symm,?_ ,?_⟩
    · exact (hEdge j).comp unitInterval.symm_involutive.injective
    · rintro _ ⟨t,rfl⟩
      exact mem_range_self (σ t)

private theorem distinct_boundary_edges_meet_at_vertex (d : Data X V J)
    {e f : J} (hef : e ≠ f) {z : X}
    (he : z ∈ range (d.arc e)) (hf : z ∈ range (d.arc f)) :
    ∃ v : V, d.vertex v = z ∧ (boundaryIncidenceGraph d).Inc e v ∧
      (boundaryIncidenceGraph d).Inc f v := by
  obtain ⟨s,hs⟩ := he
  obtain ⟨t,ht⟩ := hf
  have hend (i j : J) (hij : i ≠ j) (u v : I) (h : d.arc j v = d.arc i u) :
      ∃ w : V, d.vertex w = d.arc i u ∧ (boundaryIncidenceGraph d).Inc i w := by
    by_cases h0 : u = 0
    · subst u
      exact ⟨start d i,(d.endpoints i).1.choose_spec,
        (boundaryIncidenceGraph_inc_iff d _ _).mpr (Or.inl rfl)⟩
    by_cases h1 : u = 1
    · subst u
      exact ⟨finish d i,(d.endpoints i).2.choose_spec,
        (boundaryIncidenceGraph_inc_iff d _ _).mpr (Or.inr rfl)⟩
    have hU0 : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1
      (fun he => h0 (Subtype.ext he.symm))
    have hU1 : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2
      (fun he => h1 (Subtype.ext he))
    exact False.elim (hij.symm (d.fibers j i v u hU0 hU1 h).1)
  obtain ⟨v,hv,hev⟩ := hend e f hef s t (ht.trans hs.symm)
  obtain ⟨w,hw,hfw⟩ := hend f e hef.symm t s (hs.trans ht.symm)
  have hvw : v = w := d.vertex_injective ((hv.trans hs).trans (hw.trans ht).symm)
  exact ⟨v,hv.trans hs,hev,hvw.symm ▸ hfw⟩

private def boundaryEdges (d : Data X V J) (L : List J) : Set X :=
  {z | ∃ e ∈ L, z ∈ range (d.arc e)}

private theorem realized_boundary_path (d : Data X V J) (hEdge : ∀ j, Function.Injective (d.arc j))
    {L : List J} {a b : V} (hPath : (boundaryIncidenceGraph d).IsPath a L b)
    (hNon : L ≠ []) :
    ∃ p : Path (d.vertex a) (d.vertex b), Function.Injective p ∧ range p ⊆ boundaryEdges d L := by
  induction hPath with
  | nil => exact (hNon rfl).elim
  | @cons a b c e L hLink hTail hFresh ih =>
    obtain ⟨p,hp,hP⟩ := boundary_edge_path d hEdge hLink
    rcases eq_or_ne L [] with rfl | hL
    · obtain rfl : b = c := hTail.isWalk.eq_of_nil
      exact ⟨p,hp,fun z hz => ⟨e,List.mem_cons_self ..,hP hz⟩⟩
    · obtain ⟨q,hq,hQ⟩ := ih hL
      have hMeet (z : X) (hz : z ∈ range p) (hz' : z ∈ range q) : z = d.vertex b := by
        obtain ⟨f,hf,hzf⟩ := hQ hz'
        have hef : e ≠ f := by
          rintro rfl
          exact hFresh (Graph.mem_walkVertices_of_mem_covered ⟨e,hf,hLink.inc_left⟩)
        obtain ⟨w,hw,hew,hfw⟩ := distinct_boundary_edges_meet_at_vertex d hef (hP hz) hzf
        rcases hew.eq_or_eq_of_isLink hLink with rfl | rfl
        · exact False.elim (hFresh (Graph.mem_walkVertices_of_mem_covered ⟨f,hf,hfw⟩))
        · exact hw.symm
      refine ⟨p.trans q,path_trans_injective hp hq hMeet,?_⟩
      intro z hz
      rcases path_trans_range_subset p q hz with hz | hz
      · exact ⟨e,List.mem_cons_self ..,hP hz⟩
      · obtain ⟨f,hf,hzf⟩ := hQ hz
        exact ⟨f,List.mem_cons_of_mem e hf,hzf⟩

/-- The concrete finite frontier graph cycle gives an actual simple closed loop.
All operations are on the original arcs into the given topological space. -/
theorem actual_boundary_cycle_realizes_simple_loop
    (d : Data X V J) (hEdge : ∀ j, Function.Injective (d.arc j))
    {e : J} (hc : (boundaryIncidenceGraph d).LiesOnCycle e) : ∃ f : ClosedLoop X, f.Simple := by
  obtain ⟨a,b,L,h⟩ := hc
  obtain ⟨q,hq,hQ⟩ := boundary_edge_path d hEdge h.isLink.symm
  have hAB : a ≠ b := by
    rintro rfl
    exact zero_ne_one (hq (q.source.trans q.target.symm))
  have hL : L ≠ [] := fun he => hAB ((he ▸ h.isPath.isWalk).eq_of_nil)
  obtain ⟨p,hp,hP⟩ := realized_boundary_path d hEdge h.isPath hL
  have hMeet (z : X) (hz : z ∈ range p) (hz' : z ∈ range q) :
      z = d.vertex b ∨ z = d.vertex a := by
    obtain ⟨i,hi,hzi⟩ := hP hz
    have hei : e ≠ i := fun he => h.notMem (he ▸ hi)
    obtain ⟨v,hv,hev,_⟩ := distinct_boundary_edges_meet_at_vertex d hei (hQ hz') hzi
    rcases hev.eq_or_eq_of_isLink h.isLink with rfl | rfl
    · exact Or.inr hv.symm
    · exact Or.inl hv.symm
  let r := p.trans q
  exact ⟨⟨⟨r,r.continuous⟩,r.source.trans r.target.symm⟩,path_trans_simple hp hq hMeet⟩

end WP.V5.Stage1.FGCore
