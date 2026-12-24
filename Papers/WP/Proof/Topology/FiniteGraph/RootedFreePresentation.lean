import Papers.WP.Proof.Topology.FiniteGraph.CWHalfEdgeCover
import Mathlib.Combinatorics.SimpleGraph.Metric
import Papers.WP.Proof.Topology.FiniteGraph.CWEdgeBoundary
import Papers.WP.Proof.Topology.FiniteGraph.CWStarGeneration
import Papers.WP.Proof.Topology.FiniteGraphFundamentalGroup
import Papers.WP.Proof.Topology.FiniteGraph.FiniteClosedCover
import Hatcher.VanKampen.WedgeCircles

/-! The original finite one-dimensional CW space is connected only if its
actual graph of incident characteristic edges is connected. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

/-- The actual incidence adjacency, forgetting multiplicity only for choosing
paths through vertices. The real edge type remains unchanged. -/
def cwIncidenceGraph : SimpleGraph (Vertex (X := X)) where
  Adj v w := v ≠ w ∧ ∃ e : Edge (X := X),
    (leftVertex e = v ∧ rightVertex e = w) ∨ (rightVertex e = v ∧ leftVertex e = w)
  symm := by
    constructor
    rintro v w ⟨hne, e, h | h⟩
    · exact ⟨hne.symm, e, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨hne.symm, e, Or.inl ⟨h.2, h.1⟩⟩
  loopless := ⟨fun _ he => he.1 rfl⟩

private theorem reach_left_iff_right (root : Vertex (X := X)) (e : Edge (X := X)) :
    cwIncidenceGraph.Reachable root (leftVertex e) ↔ cwIncidenceGraph.Reachable root (rightVertex e) := by
  by_cases he : leftVertex e = rightVertex e
  · rw [he]
  · have ha : cwIncidenceGraph.Adj (leftVertex e) (rightVertex e) := ⟨he, e, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨fun h => h.trans ha.reachable, fun h => h.trans ha.symm.reachable⟩

theorem cwIncidenceGraph_reachable [PreconnectedSpace X]
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
    (root v : Vertex (X := X)) : cwIncidenceGraph.Reachable root v := by
  classical
  let reach := cwIncidenceGraph.Reachable root
  let S : Set X := {x | (∃ v : Vertex (X := X), reach v ∧ vertexPoint v = x) ∨
    ∃ e : Edge (X := X), reach (leftVertex e) ∧ x ∈ openCell 1 e}
  have hV (v : Vertex (X := X)) : vertexPoint v ∈ S ↔ reach v := by
    constructor
    · rintro (⟨w, hw, he⟩ | ⟨e, _, he⟩)
      · exact vertexPoint_injective he ▸ hw
      · exact (vertexPoint_not_mem_openEdge v e he).elim
    · intro hv
      exact Or.inl ⟨v, hv, rfl⟩
  have hE (e : Edge (X := X)) (x : X) (hx : x ∈ openCell 1 e) :
      x ∈ S ↔ reach (leftVertex e) := by
    constructor
    · rintro (⟨v, _, hv⟩ | ⟨d, hd, hD⟩)
      · exact (vertexPoint_not_mem_openEdge v e (hv ▸ hx)).elim
      · by_cases he : d = e
        · exact he ▸ hd
        · have hDis : Disjoint (openCell 1 d) (openCell 1 e) := disjoint_openCell_of_ne (by simpa using he)
          exact (disjoint_left.mp hDis hD hx).elim
    · intro he
      exact Or.inr ⟨e, he, hx⟩
  have hEC (e : Edge (X := X)) (x : X) (hx : x ∈ closedCell 1 e) :
      x ∈ S ↔ reach (leftVertex e) := by
    rw [← armImages_union] at hx
    have hArm (b : Bool) (t : unitInterval) : armMap e b t ∈ S ↔ reach (leftVertex e) := by
      by_cases ht : t = 0
      · rw [ht, armMap_zero, hV]
        cases b
        · rfl
        · exact (reach_left_iff_right root e).symm
      · exact hE _ _ (armMap_mem_openCell_of_pos e b t (lt_of_le_of_ne t.property.1 (fun h => ht h.symm)))
    rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact hArm false t
    · exact hArm true t
  have hDich (n : ℕ) (e : cell (univ : Set X) n) :
      closedCell n e ⊆ S ∨ closedCell n e ⊆ Sᶜ := by
    rcases n with _ | _ | n
    · rw [closedCell_zero_eq_singleton]
      simpa only [singleton_subset_iff, mem_compl_iff, vertexPoint] using em (vertexPoint e ∈ S)
    · by_cases he : reach (leftVertex e)
      · exact Or.inl fun x hx => (hEC e x hx).mpr he
      · exact Or.inr fun x hx => fun h => he ((hEC e x hx).mp h)
    · exact ((hhigh (n + 2) (by omega)).false e).elim
  have hSC : IsClopen S := by
    refine ⟨isClosed_of_cellwise_dichotomy S hDich, isClosed_compl_iff.mp ?_⟩
    apply isClosed_of_cellwise_dichotomy
    intro n e
    simpa only [compl_compl] using (hDich n e).symm
  have hSU : S = univ := hSC.eq_univ ⟨vertexPoint root, (hV root).mpr (SimpleGraph.Reachable.refl root)⟩
  exact (hV v).mp (hSU.symm ▸ mem_univ (vertexPoint v))

private theorem exists_adj_at_smaller_dist {V : Type*} (G : SimpleGraph V) {root v : V}
    (h : G.Reachable v root) (hne : v ≠ root) :
    ∃ w, G.Adj v w ∧ G.dist root w < G.dist root v := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ ha p =>
    refine ⟨w, ha, ?_⟩
    rw [SimpleGraph.dist_comm (G := G) (u := root) (v := w),
      SimpleGraph.dist_comm (G := G) (u := root) (v := v), ← hp]
    exact lt_of_le_of_lt (SimpleGraph.dist_le p) (Nat.lt_succ_self _)

/-- Each actual nonroot vertex is incident to an edge going strictly
down the actual shortest-route distance. -/
theorem exists_cwIncidenceGraph_parent [PreconnectedSpace X]
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
    (root v : Vertex (X := X)) (hne : v ≠ root) :
    ∃ (e : Edge (X := X)) (b : Bool), armVertex e (!b) = v ∧
      cwIncidenceGraph.dist root (armVertex e b) < cwIncidenceGraph.dist root v := by
  obtain ⟨w, ⟨_, e, he | he⟩, hlt⟩ := exists_adj_at_smaller_dist cwIncidenceGraph
    (cwIncidenceGraph_reachable hhigh v root) hne
  · refine ⟨e, true, he.1, ?_⟩
    change cwIncidenceGraph.dist root (rightVertex e) < cwIncidenceGraph.dist root v
    rwa [he.2]
  · refine ⟨e, false, he.1, ?_⟩
    change cwIncidenceGraph.dist root (leftVertex e) < cwIncidenceGraph.dist root v
    rwa [he.2]

#print axioms cwIncidenceGraph_reachable
#print axioms exists_cwIncidenceGraph_parent

end WP.Topology.FiniteGraphPI1

/-! Root routes built from the original graph's chosen strictly decreasing
incident edges. The final edge equation is literal in the original paths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X] [PreconnectedSpace X]
variable (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
variable (root : Vertex (X := X))

/-- Chosen original edge used to reach any actual nonroot vertex. -/
def cwParentEdge (v : Vertex (X := X)) (hne : v ≠ root) : Edge (X := X) :=
  (exists_cwIncidenceGraph_parent hhigh root v hne).choose

/-- Its true lower-distance endpoint in the chosen root routes. -/
def cwParentSide (v : Vertex (X := X)) (hne : v ≠ root) : Bool :=
  (exists_cwIncidenceGraph_parent hhigh root v hne).choose_spec.choose

theorem cwParent_target (v : Vertex (X := X)) (hne : v ≠ root) :
    armVertex (cwParentEdge hhigh root v hne) (!(cwParentSide hhigh root v hne)) = v :=
  (exists_cwIncidenceGraph_parent hhigh root v hne).choose_spec.choose_spec.1

theorem cwParent_lt (v : Vertex (X := X)) (hne : v ≠ root) :
    cwIncidenceGraph.dist root (armVertex (cwParentEdge hhigh root v hne) (cwParentSide hhigh root v hne)) <
      cwIncidenceGraph.dist root v :=
  (exists_cwIncidenceGraph_parent hhigh root v hne).choose_spec.choose_spec.2

/-- Actual root routes whose recursion only follows true chosen graph edges. -/
def cwRootRoute (v : Vertex (X := X)) : Path (vertexPoint root) (vertexPoint v) :=
  open Classical in
  if he : v = root then (Path.refl (vertexPoint root)).cast rfl (congrArg vertexPoint he)
  else
    let e := cwParentEdge hhigh root v he
    let b := cwParentSide hhigh root v he
    let w := armVertex e b
    (cwRootRoute w).trans ((edgeConnector e b (!b)).cast rfl
      (congrArg vertexPoint (cwParent_target hhigh root v he).symm))
termination_by cwIncidenceGraph.dist root v
decreasing_by exact cwParent_lt hhigh root v he

theorem cwRootRoute_self : cwRootRoute hhigh root root = Path.refl (vertexPoint root) := by
  rw [cwRootRoute.eq_def]
  split
  · rfl
  · rename_i h
    exact (h rfl).elim

theorem cwRootRoute_parent (v : Vertex (X := X)) (hne : v ≠ root) :
    let e := cwParentEdge hhigh root v hne
    let b := cwParentSide hhigh root v hne
    cwRootRoute hhigh root v = (cwRootRoute hhigh root (armVertex e b)).trans
      ((edgeConnector e b (!b)).cast rfl (congrArg vertexPoint (cwParent_target hhigh root v hne).symm)) := by
  dsimp only
  conv_lhs => rw [cwRootRoute.eq_def]
  simp only [dif_neg hne]

/-- The genuine selected tree edge set, without losing parallel graph edges. -/
def cwSelectedTreeEdges : Set (Edge (X := X)) :=
  range fun v : {v : Vertex (X := X) // v ≠ root} => cwParentEdge hhigh root v.val v.property

def cwRootTreeCarrier : Set X :=
  range (vertexPoint (X := X)) ∪ ⋃ e ∈ cwSelectedTreeEdges hhigh root, closedCell 1 e

private theorem range_edgeConnector_subset (e : Edge (X := X)) (b c : Bool) :
    range (edgeConnector e b c) ⊆ closedCell 1 e := by
  rintro _ ⟨t, rfl⟩
  rw [← edgePath_range]
  exact mem_range_self (Icc.convexComb (armParameter b 0) (armParameter c 0) t)

/-- The selected actual routes never leave their chosen original edge tree. -/
theorem cwRootRoute_range_subset (v : Vertex (X := X)) :
    range (cwRootRoute hhigh root v) ⊆ cwRootTreeCarrier hhigh root := by
  refine (measure (cwIncidenceGraph.dist root)).wf.induction
    (C := fun w => range (cwRootRoute hhigh root w) ⊆ cwRootTreeCarrier hhigh root) v ?_
  intro v ih
  by_cases he : v = root
  · subst v
    rw [cwRootRoute_self]
    rintro _ ⟨t, rfl⟩
    exact Or.inl (mem_range_self root)
  · let e := cwParentEdge hhigh root v he
    let b := cwParentSide hhigh root v he
    let w := armVertex e b
    rw [cwRootRoute_parent hhigh root v he]
    apply range_trans_subset
    · exact ih w (cwParent_lt hhigh root v he)
    · have hE : e ∈ cwSelectedTreeEdges hhigh root := ⟨⟨v, he⟩, rfl⟩
      intro x hx
      exact Or.inr (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨hE, range_edgeConnector_subset e b (!b) hx⟩⟩)

#print axioms cwRootRoute_parent
#print axioms cwRootRoute_range_subset

end WP.Topology.FiniteGraphPI1

/-! Edge loops using arbitrary actual vertex paths generate the same
original finite graph fundamental group. -/

noncomputable section
open Set Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1
variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

variable {x : X} (P : ∀ v : Vertex (X := X), Path x (vertexPoint v))
  (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))

private def routedSpoke {y : X} (r : PointRoute y) : Path x y :=
  (P r.vertexOf).trans r.leg

private theorem routedSpoke_star {y : X} (r : PointRoute y)
    (v : Vertex (X := X)) (hy : y ∈ vertexStar v) :
    routedSpoke P r = (P v).trans (r.starLeg v hy) := by
  have he := r.vertexOf_eq_of_mem_star v hy
  subst v
  rfl

private def compatibleSpokes (y : X) : Path x y := routedSpoke P (chosenRoute hhigh y)

private theorem compatibleSpokes_close_star [CWComplex.Finite (univ : Set X)]
    (v : Vertex (X := X)) {a b : X} (γ : Path a b) (hγ : range γ ⊆ vertexStar v) :
    LocalPathGeneration.closeClass (compatibleSpokes P hhigh) (Path.Homotopic.Quotient.mk γ) = 1 := by
  let : ContractibleSpace (vertexStar v) := contractible_vertexStar hhigh v
  have ha : a ∈ vertexStar v := hγ ⟨0,γ.source⟩
  have hb : b ∈ vertexStar v := hγ ⟨1,γ.target⟩
  let ra := chosenRoute hhigh a
  let rb := chosenRoute hhigh b
  let α := ra.starLeg v ha
  let β := rb.starLeg v hb
  have hα := ra.starLeg_range_subset v ha
  have hβ := rb.starLeg_range_subset v hb
  have he : (Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk γ) =
      Path.Homotopic.Quotient.mk β := Path.Homotopic.Quotient.eq.mpr
    (SubsetPathHomotopy.homotopic_of_range_subset (α.trans γ) β (range_trans_subset α γ hα hγ) hβ)
  unfold LocalPathGeneration.closeClass compatibleSpokes
  rw [routedSpoke_star P ra v ha,routedSpoke_star P rb v hb]
  simp only [Path.Homotopic.Quotient.mk_trans]
  rw [Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk α) (Path.Homotopic.Quotient.mk γ),he,
    ← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm]
  rfl

private def edgeLoopFrom (e : Edge (X := X)) (b c : Bool) : FundamentalGroup X x :=
  Path.Homotopic.Quotient.mk ((P (armVertex e b)).trans
    ((edgeConnector e b c).trans (P (armVertex e c)).symm))

private def endpointPathFrom (e : Edge (X := X)) (b : Bool) : Path x (edgePath e (armParameter b 0)) :=
  (P (armVertex e b)).cast rfl (armMap_zero e b)

private theorem routedSpoke_arm (e : Edge (X := X)) (b : Bool) (t : unitInterval) :
    routedSpoke P (PointRoute.arm e b t rfl) =
      (endpointPathFrom P e b).trans ((edgePath e).subpath (armParameter b 0) (armParameter b t)) := by
  change (P (armVertex e b)).trans (armPrefix e b t) = _
  rw [armPrefix_eq_subpath]
  rfl

private theorem edgeLoopFrom_raw (e : Edge (X := X)) (b c : Bool) :
    edgeLoopFrom P e b c =
      (Path.Homotopic.Quotient.mk (endpointPathFrom P e b)).trans
        ((Path.Homotopic.Quotient.mk ((edgePath e).subpath (armParameter b 0) (armParameter c 0))).trans
          (Path.Homotopic.Quotient.mk (endpointPathFrom P e c)).symm) := by
  apply congrArg Path.Homotopic.Quotient.mk
  ext s
  simp only [Path.trans_apply,endpointPathFrom,edgeConnector]
  split_ifs <;> rfl

private theorem compatibleSpokes_close_edge
    (e : Edge (X := X)) {a b : X} (γ : Path a b) (hγ : range γ ⊆ openCell 1 e) :
    ∃ i j : Bool,
      LocalPathGeneration.closeClass (compatibleSpokes P hhigh) (Path.Homotopic.Quotient.mk γ) =
        edgeLoopFrom P e i j := by
  have ha : a ∈ openCell 1 e := hγ ⟨0,γ.source⟩
  have hb : b ∈ openCell 1 e := hγ ⟨1,γ.target⟩
  obtain ⟨i,s,hs,hr,hpos⟩ := (chosenRoute hhigh a).eq_arm_of_mem_openEdge e ha
  obtain ⟨j,t,ht,hr',hpos'⟩ := (chosenRoute hhigh b).eq_arm_of_mem_openEdge e hb
  subst a
  subst b
  refine ⟨i,j,?_⟩
  have hhom := path_homotopic_edge_subpath hhigh e (armParameter i s) (armParameter j t)
    (armParameter_mem_Ioo_of_pos i s hpos) (armParameter_mem_Ioo_of_pos j t hpos') γ hγ
  unfold LocalPathGeneration.closeClass compatibleSpokes
  erw [hr,hr',routedSpoke_arm,routedSpoke_arm,Path.Homotopic.Quotient.eq.mpr hhom,
    Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,edgeLoopFrom_raw]
  exact PathClassAlgebra.close_subpaths (edgePath e) (armParameter i 0) (armParameter j 0)
    (armParameter i s) (armParameter j t) _ _

private theorem edgeLoopFrom_same (e : Edge (X := X)) (b : Bool) : edgeLoopFrom P e b b = 1 := by
  unfold edgeLoopFrom
  rw [edgeConnector_same]
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm]
  rfl

private theorem edgeLoopFrom_reverse (e : Edge (X := X)) :
    edgeLoopFrom P e true false = (edgeLoopFrom P e false true)⁻¹ := by
  unfold edgeLoopFrom
  rw [edgeConnector_reverse,edgeConnector_forward]
  change (Path.Homotopic.Quotient.mk (P (rightVertex e))).trans
    ((Path.Homotopic.Quotient.mk (orientedEdgePath e)).symm.trans
      (Path.Homotopic.Quotient.mk (P (leftVertex e))).symm) =
    ((Path.Homotopic.Quotient.mk (P (leftVertex e))).trans
      ((Path.Homotopic.Quotient.mk (orientedEdgePath e)).trans
        (Path.Homotopic.Quotient.mk (P (rightVertex e))).symm)).symm
  rw [PathClassAlgebra.symm_trans_eq,PathClassAlgebra.symm_trans_eq]
  simp only [← Path.Homotopic.Quotient.mk_symm,Path.symm_symm,Path.Homotopic.Quotient.trans_assoc]


/-- Edge generator based using the exact supplied path to each vertex. -/
def cwRoutedGenerator (P : ∀ v : Vertex (X := X), Path x (vertexPoint v))
    (e : Edge (X := X)) : FundamentalGroup X x := edgeLoopFrom P e false true

theorem cwRoutedGenerator_eq_path (P : ∀ v : Vertex (X := X), Path x (vertexPoint v))
    (e : Edge (X := X)) : cwRoutedGenerator P e = Path.Homotopic.Quotient.mk
      ((P (leftVertex e)).trans ((orientedEdgePath e).trans (P (rightVertex e)).symm)) := by
  unfold cwRoutedGenerator edgeLoopFrom
  rw [edgeConnector_forward]
  rfl

include hhigh in
/-- Every based loop in the original graph is generated by the edge loops
closed with these actual vertex routes. -/
theorem cwRoutedGenerator_closure [CWComplex.Finite (univ : Set X)] [PreconnectedSpace X] :
    Subgroup.closure (range (cwRoutedGenerator P)) = ⊤ := by
  apply LocalPathGeneration.subgroup_eq_top_of_open_cover graphCover
    (graphCover_isOpen hhigh) (graphCover_covers hhigh) (compatibleSpokes P hhigh)
  intro i a b γ hγ
  cases i with
  | inl v =>
    rw [compatibleSpokes_close_star P hhigh v γ hγ]
    exact Subgroup.one_mem _
  | inr e =>
    obtain ⟨s,r,hr⟩ := compatibleSpokes_close_edge P hhigh e γ hγ
    rw [hr]
    have h : edgeLoopFrom P e false true ∈ Subgroup.closure (range (cwRoutedGenerator P)) :=
      Subgroup.subset_closure ⟨e, rfl⟩
    cases s <;> cases r
    · rw [edgeLoopFrom_same]; exact Subgroup.one_mem _
    · exact h
    · rw [edgeLoopFrom_reverse]; exact Subgroup.inv_mem _ h
    · rw [edgeLoopFrom_same]; exact Subgroup.one_mem _

/-- The chosen closing route makes the edge loop trivial if the right route
is the left route followed by the original oriented edge. -/
theorem cwRoutedGenerator_eq_one_of_right (P : ∀ v : Vertex (X := X), Path x (vertexPoint v))
    (e : Edge (X := X))
    (h : P (rightVertex e) = (P (leftVertex e)).trans (orientedEdgePath e)) :
    cwRoutedGenerator P e = 1 := by
  unfold cwRoutedGenerator edgeLoopFrom
  rw [edgeConnector_forward]
  change Path.Homotopic.Quotient.mk ((P (leftVertex e)).trans
    ((orientedEdgePath e).trans (P (rightVertex e)).symm)) = _
  rw [h,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm]
  rfl

/-- The analogous cancellation with the original reverse directed edge. -/
theorem cwRoutedGenerator_eq_one_of_left (P : ∀ v : Vertex (X := X), Path x (vertexPoint v))
    (e : Edge (X := X))
    (h : P (leftVertex e) = (P (rightVertex e)).trans (orientedEdgePath e).symm) :
    cwRoutedGenerator P e = 1 := by
  have hi : edgeLoopFrom P e true false = 1 := by
    unfold edgeLoopFrom
    rw [edgeConnector_reverse]
    change Path.Homotopic.Quotient.mk ((P (rightVertex e)).trans
      ((orientedEdgePath e).symm.trans (P (leftVertex e)).symm)) = _
    rw [h,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.trans_symm]
    rfl
  rw [edgeLoopFrom_reverse] at hi
  change edgeLoopFrom P e false true = 1
  exact inv_eq_one.mp hi

#print axioms cwRoutedGenerator_closure

end WP.Topology.FiniteGraphPI1

/-! A map on the original finite graph that collapses prescribed edges and
records each other edge winding in its own genuine wedge circle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology Metric RelCWComplex

namespace WP.Topology.FiniteGraphPI1
open Hatcher

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

abbrev cwGraphWedge (T : Set (Edge (X := X))) :=
  PointedWedge (fun _ : {e : Edge (X := X) // e ∉ T} => _root_.Circle) (fun _ => (1 : _root_.Circle))

def cwGraphWedgeBase (T : Set (Edge (X := X))) : cwGraphWedge T :=
  PointedWedge.basepoint (fun _ : {e : Edge (X := X) // e ∉ T} => (1 : _root_.Circle))

/-- The literal edge parameter is sent to its circle's standard winding-one
loop, or constantly to the wedge basepoint for a selected tree edge. -/
def cwEdgeWedgeParameter (T : Set (Edge (X := X))) (e : Edge (X := X)) : C(unitInterval, cwGraphWedge T) :=
  open Classical in
  if h : e ∈ T then ContinuousMap.const _ (cwGraphWedgeBase T)
  else
    let i : {j : Edge (X := X) // j ∉ T} := ⟨e,h⟩
    ⟨fun t => PointedWedge.inclusion (fun _ => (1 : _root_.Circle)) i (Hatcher.Circle.loopOfInt 1 t),
      (PointedWedge.continuous_inclusion (fun _ => (1 : _root_.Circle)) i).comp
        (Hatcher.Circle.loopOfInt 1).continuous⟩

theorem cwEdgeWedgeParameter_endpoint (T : Set (Edge (X := X))) (e : Edge (X := X)) (t : unitInterval)
    (ht : t = 0 ∨ t = 1) : cwEdgeWedgeParameter T e t = cwGraphWedgeBase T := by
  classical
  unfold cwEdgeWedgeParameter
  split_ifs with he
  · rfl
  · let i : {j : Edge (X := X) // j ∉ T} := ⟨e,he⟩
    rcases ht with rfl | rfl
    · change PointedWedge.inclusion (fun _ => (1 : _root_.Circle)) i ((Hatcher.Circle.loopOfInt 1) 0) = _
      rw [Path.source, PointedWedge.inclusion_basepoint]
      rfl
    · change PointedWedge.inclusion (fun _ => (1 : _root_.Circle)) i ((Hatcher.Circle.loopOfInt 1) 1) = _
      rw [Path.target, PointedWedge.inclusion_basepoint]
      rfl

private theorem edgeParameter_agrees_on_fibre (T : Set (Edge (X := X))) (e : Edge (X := X))
    (s t : unitInterval) (he : edgePath e s = edgePath e t) :
    cwEdgeWedgeParameter T e s = cwEdgeWedgeParameter T e t := by
  by_cases hs : s ∈ Ioo (0 : unitInterval) 1
  · have hsO : edgePath e s ∈ openCell 1 e := by
      rw [← edgePath_image_Ioo]; exact mem_image_of_mem _ hs
    have ht : t ∈ Ioo (0 : unitInterval) 1 := by
      refine ⟨lt_of_le_of_ne (by exact t.property.1) ?_, lt_of_le_of_ne (by exact t.property.2) ?_⟩
      · intro hz; subst t; exact edgePath_zero_not_mem_openCell e (he ▸ hsO)
      · intro hz; subst t; exact edgePath_one_not_mem_openCell e (he ▸ hsO)
    rw [edgePath_injOn_Ioo e hs ht he]
  · have hs' : s = 0 ∨ s = 1 := by
      by_contra! h
      exact hs ⟨lt_of_le_of_ne (by exact s.property.1) h.1.symm, lt_of_le_of_ne (by exact s.property.2) h.2⟩
    have ht' : t = 0 ∨ t = 1 := by
      by_contra! h
      have ht : t ∈ Ioo (0 : unitInterval) 1 :=
        ⟨lt_of_le_of_ne (by exact t.property.1) h.1.symm, lt_of_le_of_ne (by exact t.property.2) h.2⟩
      have htO : edgePath e t ∈ openCell 1 e := by
        rw [← edgePath_image_Ioo]; exact mem_image_of_mem _ ht
      rcases hs' with rfl | rfl
      · exact edgePath_zero_not_mem_openCell e (he.symm ▸ htO)
      · exact edgePath_one_not_mem_openCell e (he.symm ▸ htO)
    rw [cwEdgeWedgeParameter_endpoint _ _ _ hs', cwEdgeWedgeParameter_endpoint _ _ _ ht']

private theorem exists_cwClosedEdgeWedgeMap (T : Set (Edge (X := X))) (e : Edge (X := X)) :
    ∃ F : C(closedCell 1 e, cwGraphWedge T),
      ∀ t : unitInterval, F ⟨edgePath e t, edgePath_range e ▸ mem_range_self t⟩ = cwEdgeWedgeParameter T e t := by
  classical
  let m (t : unitInterval) : closedCell 1 e := ⟨edgePath e t, edgePath_range e ▸ mem_range_self t⟩
  have hm : Continuous m := (edgePath e).continuous.subtype_mk _
  have hSurj : Function.Surjective m := by
    intro x
    have hx : x.val ∈ range (edgePath e) := by rw [edgePath_range]; exact x.property
    obtain ⟨t, ht⟩ := hx
    exact ⟨t, Subtype.ext ht⟩
  let pre (x : closedCell 1 e) := Classical.choose (hSurj x)
  have hp (x : closedCell 1 e) : m (pre x) = x := Classical.choose_spec (hSurj x)
  let F (x : closedCell 1 e) := cwEdgeWedgeParameter T e (pre x)
  have hParam (t : unitInterval) : F (m t) = cwEdgeWedgeParameter T e t :=
    edgeParameter_agrees_on_fibre T e _ _ (congrArg Subtype.val (hp (m t)))
  refine ⟨⟨F, ?_⟩, hParam⟩
  have hq := IsQuotientMap.of_surjective_continuous hSurj hm
  apply hq.continuous_iff.mpr
  simpa only [show F ∘ m = cwEdgeWedgeParameter T e from funext hParam] using (cwEdgeWedgeParameter T e).continuous

variable [CWComplex.Finite (univ : Set X)]

/-- A true finite-CW wedge map with its exact value at every original vertex
and every original edge parameter. -/
theorem exists_cwGraphWedgeMap (T : Set (Edge (X := X)))
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) :
    ∃ F : C(X, cwGraphWedge T), (∀ v, F (vertexPoint v) = cwGraphWedgeBase T) ∧
      ∀ (e : Edge (X := X)) (t : unitInterval), F (edgePath e t) = cwEdgeWedgeParameter T e t := by
  classical
  let J := Vertex (X := X) ⊕ Edge (X := X)
  let _ : Finite (Vertex (X := X)) := CWComplex.FiniteType.finite_cell 0
  let _ : Finite (Edge (X := X)) := CWComplex.FiniteType.finite_cell 1
  let S : J → Set X := Sum.elim (closedCell 0) (closedCell 1)
  have hS : ∀ j, IsClosed (S j) := by rintro (v | e) <;> exact isClosed_closedCell
  have hCover : ⋃ j, S j = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨v, hv⟩ | ⟨e, b, t, ht⟩ := exists_vertex_or_halfEdge hhigh x
    · refine ⟨Sum.inl v, ?_⟩
      change x ∈ closedCell 0 v
      simp only [closedCell_zero_eq_singleton, mem_singleton_iff]
      exact hv.symm
    · refine ⟨Sum.inr e, ?_⟩
      change x ∈ closedCell 1 e
      rw [← edgePath_range, ← ht]
      exact mem_range_self (armParameter b t)
  choose f hf using exists_cwClosedEdgeWedgeMap T
  let maps (j : J) : C(S j, cwGraphWedge T) := match j with
    | .inl _ => ContinuousMap.const _ (cwGraphWedgeBase T)
    | .inr e => f e
  have hVertex (e : Edge (X := X)) (v : Vertex (X := X)) (h : vertexPoint v ∈ closedCell 1 e) :
      f e ⟨vertexPoint v, h⟩ = cwGraphWedgeBase T := by
    obtain ⟨t, ht⟩ := (edgePath_range e).symm ▸ h
    have ht' : t = 0 ∨ t = 1 := by
      by_contra! hn
      have hi : t ∈ Ioo (0 : unitInterval) 1 :=
        ⟨lt_of_le_of_ne (by exact t.property.1) hn.1.symm, lt_of_le_of_ne (by exact t.property.2) hn.2⟩
      exact vertexPoint_not_mem_openEdge v e (ht ▸ (edgePath_image_Ioo e ▸ mem_image_of_mem _ hi))
    rw [← show (⟨edgePath e t, edgePath_range e ▸ mem_range_self t⟩ : closedCell 1 e) =
      ⟨vertexPoint v, h⟩ from Subtype.ext ht, hf, cwEdgeWedgeParameter_endpoint _ _ _ ht']
  have hAgreement : ∀ i j x hi hj, maps i ⟨x, hi⟩ = maps j ⟨x, hj⟩ := by
    rintro (v | e) (w | d) x hi hj
    · rfl
    · have hx : x = vertexPoint v := by simpa only [S, Sum.elim_inl, closedCell_zero_eq_singleton, mem_singleton_iff, vertexPoint] using hi
      subst x
      exact (hVertex d v hj).symm
    · have hx : x = vertexPoint w := by simpa only [S, Sum.elim_inl, closedCell_zero_eq_singleton, mem_singleton_iff, vertexPoint] using hj
      subst x
      exact hVertex e w hi
    · by_cases he : e = d
      · subst d; rfl
      · have hd : Disjoint (closedCell 1 e) (openCell 1 d) :=
          disjoint_closedCell_openCell_of_le_ne e d le_rfl (by simpa using he)
        have hx : x ∈ range (edgePath d) := by
          rw [edgePath_range]
          exact hj
        obtain ⟨t, ht⟩ := hx
        have ht' : t = 0 ∨ t = 1 := by
          by_contra! hn
          have hT : t ∈ Ioo (0 : unitInterval) 1 :=
            ⟨lt_of_le_of_ne (by exact t.property.1) hn.1.symm, lt_of_le_of_ne (by exact t.property.2) hn.2⟩
          exact (disjoint_left.mp hd) hi (ht ▸ (edgePath_image_Ioo d ▸ mem_image_of_mem _ hT))
        have hx : ∃ v, vertexPoint v = x := by
          rcases ht' with rfl | rfl
          · exact ⟨leftVertex d, (vertexPoint_left d).trans ((edgePath d).source.symm.trans ht)⟩
          · exact ⟨rightVertex d, (vertexPoint_right d).trans ((edgePath d).target.symm.trans ht)⟩
        obtain ⟨v, rfl⟩ := hx
        exact (hVertex e v hi).trans (hVertex d v hj).symm
  let F := WP.Topology.FiniteClosedCover.glue S hS hCover maps hAgreement
  refine ⟨F, ?_, ?_⟩
  · intro v
    let x : S (.inl v) := ⟨vertexPoint v, by simp only [S, Sum.elim_inl, closedCell_zero_eq_singleton, mem_singleton_iff, vertexPoint]⟩
    exact WP.Topology.FiniteClosedCover.glue_coe S hS hCover maps hAgreement (.inl v) x
  · intro e t
    let x : S (.inr e) := ⟨edgePath e t, by
      change edgePath e t ∈ closedCell 1 e
      rw [← edgePath_range]
      exact mem_range_self t⟩
    exact (WP.Topology.FiniteClosedCover.glue_coe S hS hCover maps hAgreement (.inr e) x).trans (hf e t)

#print axioms exists_cwGraphWedgeMap

end WP.Topology.FiniteGraphPI1

/-! Free fundamental group of the original finite graph. The chosen root
routes kill the tree edges and the actual wedge map detects the others. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Topology RelCWComplex

namespace WP.Topology.FiniteGraphPI1
open Hatcher

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X] [PreconnectedSpace X]
variable (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
variable (root : Vertex (X := X))

private theorem route_cast_of_vertex_eq (P : ∀ v : Vertex (X := X), Path (vertexPoint root) (vertexPoint v))
    {v w : Vertex (X := X)} (h : v = w) :
    (P w).cast rfl (congrArg vertexPoint h) = P v := by
  subst w; rfl

private theorem path_trans_cast_target {A : Type} [TopologicalSpace A] {x y z z' : A}
    (p : Path x y) (q : Path y z) (h : z' = z) :
    (p.trans (q.cast rfl h)).cast rfl h.symm = p.trans q := by subst z'; rfl

theorem cwRootRoutedGenerator_tree_eq_one (e : Edge (X := X))
    (he : e ∈ cwSelectedTreeEdges hhigh root) : cwRoutedGenerator (cwRootRoute hhigh root) e = 1 := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := he
  let e := cwParentEdge hhigh root v hv
  let b := cwParentSide hhigh root v hv
  let P := cwRootRoute hhigh root
  have hTarget : armVertex e (!b) = v := cwParent_target hhigh root v hv
  have hPath : P (armVertex e (!b)) = (P (armVertex e b)).trans (edgeConnector e b (!b)) := by
    calc
      _ = (P v).cast rfl (congrArg vertexPoint hTarget) := (route_cast_of_vertex_eq root P hTarget).symm
      _ = _ := by
        dsimp only [P]
        rw [cwRootRoute_parent hhigh root v hv]
        exact path_trans_cast_target _ _ (congrArg vertexPoint hTarget.symm)
  change cwRoutedGenerator P e = 1
  by_cases hb : b = false
  · rw [hb] at hPath
    change P (rightVertex e) = (P (leftVertex e)).trans (edgeConnector e false true) at hPath
    rw [edgeConnector_forward] at hPath
    exact cwRoutedGenerator_eq_one_of_right P e hPath
  · have hb' : b = true := Bool.eq_true_of_ne_false hb
    rw [hb'] at hPath
    change P (leftVertex e) = (P (rightVertex e)).trans (edgeConnector e true false) at hPath
    rw [edgeConnector_reverse] at hPath
    exact cwRoutedGenerator_eq_one_of_left P e hPath

private def cwGraphWedgeEdgeLoop (T : Set (Edge (X := X))) (e : Edge (X := X)) :
    Path (cwGraphWedgeBase T) (cwGraphWedgeBase T) where
  toFun := cwEdgeWedgeParameter T e
  continuous_toFun := (cwEdgeWedgeParameter T e).continuous
  source' := cwEdgeWedgeParameter_endpoint T e _ (Or.inl rfl)
  target' := cwEdgeWedgeParameter_endpoint T e _ (Or.inr rfl)

private theorem cwGraphWedgeEdgeLoop_eval {T : Set (Edge (X := X))} (e : {e : Edge (X := X) // e ∉ T}) :
    fundamentalGroupEquivWedgeCircles (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (cwGraphWedgeEdgeLoop T e.val))) = FreeGroup.of e := by
  let inc : C(_root_.Circle, cwGraphWedge T) := ⟨PointedWedge.inclusion (fun _ => (1 : _root_.Circle)) e,
    PointedWedge.continuous_inclusion (fun _ => (1 : _root_.Circle)) e⟩
  have hInc : inc 1 = cwGraphWedgeBase T := PointedWedge.inclusion_basepoint _ _
  have h := fundamentalGroupEquivWedgeCircles_inclusion_loopOfInt e 1
  have hPath : cwGraphWedgeEdgeLoop T e.val =
      ((Hatcher.Circle.loopOfInt 1).map inc.continuous).cast hInc.symm hInc.symm := by
    ext t
    change cwEdgeWedgeParameter T e.val t = inc (Hatcher.Circle.loopOfInt 1 t)
    simp only [cwEdgeWedgeParameter, dif_neg e.property] <;> rfl
  have hMap : Path.Homotopic.Quotient.mk (((Hatcher.Circle.loopOfInt 1).map inc.continuous).cast
      hInc.symm hInc.symm) = (FundamentalGroup.mapOfEq inc hInc)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Hatcher.Circle.loopOfInt 1))) := by
    rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map, FundamentalGroup.mapOfEq_apply]
  rw [hPath, hMap]
  change fundamentalGroupEquivWedgeCircles ((FundamentalGroup.mapOfEq inc hInc)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Hatcher.Circle.loopOfInt 1)))) = _
  simpa only [zpow_one, inc, cwGraphWedgeBase] using h

variable [CWComplex.Finite (univ : Set X)]

include hhigh in
/-- The exact wedge map reads the routed loop of each non-tree edge as
the corresponding actual generator in a free group. -/
theorem exists_cwGraph_wedgeReadMap :
    let T := cwSelectedTreeEdges hhigh root
    let α := {e : Edge (X := X) // e ∉ T}
    ∃ D : FundamentalGroup X (vertexPoint root) →* FreeGroup α,
      ∀ e : α, D (cwRoutedGenerator (cwRootRoute hhigh root) e.val) = FreeGroup.of e := by
  classical
  let T := cwSelectedTreeEdges hhigh root
  let α := {e : Edge (X := X) // e ∉ T}
  let x := vertexPoint root
  let P := cwRootRoute hhigh root
  let base := cwGraphWedgeBase T
  obtain ⟨F, hFv, hFe⟩ := exists_cwGraphWedgeMap T hhigh
  let D : FundamentalGroup X x →* FreeGroup α :=
    fundamentalGroupEquivWedgeCircles.toMonoidHom.comp (FundamentalGroup.mapOfEq F (hFv root))
  have hTree (v : Vertex (X := X)) (t : unitInterval) : F (P v t) = base := by
    have h := cwRootRoute_range_subset hhigh root v (mem_range_self t)
    rcases h with ⟨v, hv⟩ | h
    · rw [← hv]; exact hFv v
    · obtain ⟨e, he⟩ := mem_iUnion.mp h
      obtain ⟨heT, hT⟩ := mem_iUnion.mp he
      obtain ⟨t, ht⟩ := (edgePath_range e).symm ▸ hT
      rw [← ht, hFe]
      have heT' : e ∈ T := heT
      rw [cwEdgeWedgeParameter, dite_eq_left heT']
      rfl
  have hD (e : α) : D (cwRoutedGenerator P e.val) = FreeGroup.of e := by
    let q := (P (leftVertex e.val)).trans
      ((orientedEdgePath e.val).trans (P (rightVertex e.val)).symm)
    have hPath : (q.map F.continuous).cast (hFv root).symm (hFv root).symm =
        (Path.refl base).trans ((cwGraphWedgeEdgeLoop T e.val).trans (Path.refl base).symm) := by
      ext t
      simp only [q, Path.trans_apply, Path.map_coe, Function.comp_apply, Path.cast_coe, Path.symm_apply]
      split_ifs
      · exact hTree _ _
      · exact hFe _ _
      · exact hTree _ _
    change fundamentalGroupEquivWedgeCircles (FundamentalGroup.mapOfEq F (hFv root)
      (cwRoutedGenerator P e.val)) = _
    rw [cwRoutedGenerator_eq_path, FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast, hPath]
    rw [show (Path.refl base).symm = Path.refl base by ext t; rfl]
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
    change fundamentalGroupEquivWedgeCircles (FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.refl base).trans
        ((Path.Homotopic.Quotient.mk (cwGraphWedgeEdgeLoop T e.val)).trans
          (Path.Homotopic.Quotient.refl base)))) = _
    rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
    exact cwGraphWedgeEdgeLoop_eval e
  exact ⟨D, hD⟩

include hhigh in
/-- The generators of the true graph outside its selected root-edge tree
freely generate the original topological fundamental group. -/
theorem exists_cwGraph_freeFundamentalGroup_at_vertex :
    ∃ α : Type, Nonempty (FreeGroup α ≃* FundamentalGroup X (vertexPoint root)) := by
  classical
  let T := cwSelectedTreeEdges hhigh root
  let α := {e : Edge (X := X) // e ∉ T}
  let x := vertexPoint root
  let P := cwRootRoute hhigh root
  let I : FreeGroup α →* FundamentalGroup X x := FreeGroup.lift fun e => cwRoutedGenerator P e.val
  obtain ⟨D, hD⟩ := exists_cwGraph_wedgeReadMap hhigh root
  have hI (e : α) : I (FreeGroup.of e) = cwRoutedGenerator P e.val :=
    FreeGroup.lift_apply_of
  have hDI : D.comp I = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro e
    change D (I (FreeGroup.of e)) = FreeGroup.of e
    rw [hI]
    exact hD e
  have hInj : Function.Injective I := by
    intro a b hab
    have he := congrArg D hab
    change (D.comp I) a = (D.comp I) b at he
    rwa [hDI] at he
  have hSurj : Function.Surjective I := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← cwRoutedGenerator_closure P hhigh]
    apply (Subgroup.closure_le I.range).mpr
    rintro _ ⟨e, rfl⟩
    by_cases he : e ∈ T
    · exact ⟨1, (map_one I).trans (cwRootRoutedGenerator_tree_eq_one hhigh root e he).symm⟩
    · exact ⟨FreeGroup.of (⟨e, he⟩ : α), hI _⟩
  exact ⟨α, ⟨MulEquiv.ofBijective I ⟨hInj, hSurj⟩⟩⟩

include hhigh in
/-- The same free presentation at any original graph point. -/
theorem exists_cwGraph_freeFundamentalGroup (x : X) :
    ∃ α : Type, Nonempty (FreeGroup α ≃* FundamentalGroup X x) := by
  have hV : Nonempty (Vertex (X := X)) := by
    rcases exists_vertex_or_halfEdge hhigh x with ⟨v, _⟩ | ⟨e, _, _, _⟩
    · exact ⟨v⟩
    · exact ⟨leftVertex e⟩
  obtain ⟨v⟩ := hV
  obtain ⟨α, ⟨e⟩⟩ := exists_cwGraph_freeFundamentalGroup_at_vertex hhigh v
  obtain ⟨p⟩ := joined_of_cw_preconnected (vertexPoint v) x
  exact ⟨α, ⟨e.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath p)⟩⟩

#print axioms exists_cwGraph_freeFundamentalGroup_at_vertex
#print axioms exists_cwGraph_freeFundamentalGroup

end WP.Topology.FiniteGraphPI1
