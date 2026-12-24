import Papers.WP.Proof.Topology.FiniteGraph.RootedFreePresentation
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Tactic.Group

/-! Products of assigned transports along the graph's original chosen root
routes, with the exact compatibility along the actual selected edges. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X] [PreconnectedSpace X]
variable {G : Type*} [Group G]

/-- The reverse walk along the same actual edge has inverse transport. -/
def cwDirectedTransfer (A : Edge (X := X) → G) (e : Edge (X := X)) (b : Bool) : G :=
  if b then (A e)⁻¹ else A e

variable (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
variable (root : Vertex (X := X)) (A : Edge (X := X) → G)

/-- A path's inverse-deck convention uses later edge transports on the left. -/
def cwRootTransfer (v : Vertex (X := X)) : G :=
  open Classical in
  if he : v = root then 1
  else
    let e := cwParentEdge hhigh root v he
    let b := cwParentSide hhigh root v he
    cwDirectedTransfer A e b * cwRootTransfer (armVertex e b)
termination_by cwIncidenceGraph.dist root v
decreasing_by exact cwParent_lt hhigh root v he

@[simp] theorem cwRootTransfer_self : cwRootTransfer hhigh root A root = 1 := by
  rw [cwRootTransfer.eq_def]
  split
  · rfl
  · rename_i h
    exact (h rfl).elim

theorem cwRootTransfer_parent (v : Vertex (X := X)) (he : v ≠ root) :
    let e := cwParentEdge hhigh root v he
    let b := cwParentSide hhigh root v he
    cwRootTransfer hhigh root A v = cwDirectedTransfer A e b * cwRootTransfer hhigh root A (armVertex e b) := by
  dsimp only
  conv_lhs => rw [cwRootTransfer.eq_def]
  rw [dif_neg he]

/-- Relative transports along selected tree edges are identically the
prescribed labels, including when the root route follows one backwards. -/
theorem cwRootTransfer_tree_compatibility (e : Edge (X := X)) (he : e ∈ cwSelectedTreeEdges hhigh root) :
    cwRootTransfer hhigh root A (rightVertex e) = A e * cwRootTransfer hhigh root A (leftVertex e) := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := he
  let e := cwParentEdge hhigh root v hv
  let b := cwParentSide hhigh root v hv
  let K := cwRootTransfer hhigh root A
  have hEdge : K (armVertex e (!b)) = cwDirectedTransfer A e b * K (armVertex e b) := by
    rw [cwParent_target hhigh root v hv]
    exact cwRootTransfer_parent hhigh root A v hv
  by_cases hb : b = false
  · rw [hb] at hEdge
    exact hEdge
  · have hb' : b = true := Bool.eq_true_of_ne_false hb
    rw [hb'] at hEdge
    change K (leftVertex e) = (A e)⁻¹ * K (rightVertex e) at hEdge
    change K (rightVertex e) = A e * K (leftVertex e)
    rw [hEdge, ← mul_assoc, mul_inv_cancel, one_mul]

#print axioms cwRootTransfer_tree_compatibility

end WP.Topology.FiniteGraphPI1

/-! Lifting the actual root graph routes through specified original edge
lifts. Every root endpoint uses precisely the associated group product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X E Y : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]
variable [CWComplex (univ : Set X)] [T2Space X] [PreconnectedSpace X]
variable {G : Type*} [Group G] [MulAction G E] [ContinuousConstSMul G E]
variable (p : C(E,Y)) (f : C(X,Y)) (r : Vertex (X := X) → E) (A : Edge (X := X) → G)
variable (hInv : ∀ (a : G) (z : E), p (a • z) = p z)
variable (hEdge : ∀ e : Edge (X := X),
  ∃ l : Path (r (leftVertex e)) ((A e)⁻¹ • r (rightVertex e)),
    ∀ t, p (l t) = f (orientedEdgePath e t))

include hInv hEdge in
/-- The reverse original edge lift is obtained by reversing the given
path and acting by its original group element. -/
theorem exists_cwDirectedEdge_lift (e : Edge (X := X)) (b : Bool) :
    ∃ l : Path (r (armVertex e b)) ((cwDirectedTransfer A e b)⁻¹ • r (armVertex e (!b))),
      ∀ t, p (l t) = f (edgeConnector e b (!b) t) := by
  obtain ⟨l, hl⟩ := hEdge e
  cases b
  · change ∃ q : Path (r (leftVertex e)) ((A e)⁻¹ • r (rightVertex e)),
        ∀ t, p (q t) = f (edgeConnector e false true t)
    rw [edgeConnector_forward]
    exact ⟨l, hl⟩
  · change ∃ q : Path (r (rightVertex e)) (((A e)⁻¹)⁻¹ • r (leftVertex e)),
        ∀ t, p (q t) = f (edgeConnector e true false t)
    rw [inv_inv, edgeConnector_reverse]
    let z := (l.symm.map (continuous_const_smul (A e))).cast
      (smul_inv_smul _ _).symm rfl
    have hz (t : unitInterval) : p (z t) = f ((orientedEdgePath e).symm t) := by
      change p (A e • l (unitInterval.symm t)) = f (orientedEdgePath e (unitInterval.symm t))
      rw [hInv]
      exact hl _
    exact ⟨z, hz⟩

include hInv hEdge in
/-- The lift of the actual chosen root path has the endpoint dictated
by its literal finite sequence of the original group transports. -/
theorem exists_cwRootRoute_lift (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
    (root v : Vertex (X := X)) (hR : p (r root) = f (vertexPoint root)) :
    let K := cwRootTransfer hhigh root A
    ∃ l : Path (r root) ((K v)⁻¹ • r v), ∀ t, p (l t) = f (cwRootRoute hhigh root v t) := by
  let K := cwRootTransfer hhigh root A
  refine (measure (cwIncidenceGraph.dist root)).wf.induction
    (C := fun w => ∃ l : Path (r root) ((K w)⁻¹ • r w),
      ∀ t, p (l t) = f (cwRootRoute hhigh root w t)) v ?_
  intro v ih
  by_cases he : v = root
  · subst v
    have hK : K root = 1 := cwRootTransfer_self hhigh root A
    rw [hK, inv_one, one_smul, cwRootRoute_self]
    exact ⟨Path.refl _, fun _ => hR⟩
  · let e := cwParentEdge hhigh root v he
    let b := cwParentSide hhigh root v he
    let u := armVertex e b
    have hTar : armVertex e (!b) = v := cwParent_target hhigh root v he
    obtain ⟨l₀, hl₀⟩ := ih u (cwParent_lt hhigh root v he)
    obtain ⟨l₁, hl₁⟩ := exists_cwDirectedEdge_lift p f r A hInv hEdge e b
    have hStep : K v = cwDirectedTransfer A e b * K u := cwRootTransfer_parent hhigh root A v he
    have heK : (K v)⁻¹ • r v = (K u)⁻¹ • ((cwDirectedTransfer A e b)⁻¹ • r (armVertex e (!b))) := by
      rw [hStep, mul_inv_rev, mul_smul, hTar]
    let l := l₀.trans ((l₁.map (continuous_const_smul (K u)⁻¹)).cast rfl heK)
    refine ⟨l, ?_⟩
    intro t
    change p (l t) = _
    rw [cwRootRoute_parent hhigh root v he]
    simp only [l, Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
    split_ifs
    · exact hl₀ _
    · rw [hInv]
      exact hl₁ _

include hInv hEdge in
/-- The literal lifted based edge loop, before taking its path class. The
deck endpoint has the inverse of the relative root-route group product. -/
theorem exists_cwRoutedEdgeLoop_lift
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
    (root : Vertex (X := X)) (hR : p (r root) = f (vertexPoint root)) (e : Edge (X := X)) :
    let P := cwRootRoute hhigh root
    let K := cwRootTransfer hhigh root A
    let d := (K (rightVertex e))⁻¹ * A e * K (leftVertex e)
    let edgeLoop := (P (leftVertex e)).trans ((orientedEdgePath e).trans (P (rightVertex e)).symm)
    ∃ l : Path (r root) (d⁻¹ • r root), ∀ t, p (l t) = f (edgeLoop t) := by
  let P := cwRootRoute hhigh root
  let K := cwRootTransfer hhigh root A
  let a := K (leftVertex e)
  let b := K (rightVertex e)
  let d := b⁻¹ * A e * a
  obtain ⟨l₀, hl₀⟩ := exists_cwRootRoute_lift p f r A hInv hEdge hhigh root (leftVertex e) hR
  obtain ⟨l₁, hl₁⟩ := hEdge e
  obtain ⟨l₂, hl₂⟩ := exists_cwRootRoute_lift p f r A hInv hEdge hhigh root (rightVertex e) hR
  have hFrom : a⁻¹ • ((A e)⁻¹ • r (rightVertex e)) = d⁻¹ • (b⁻¹ • r (rightVertex e)) := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    dsimp only [d]
    group
  let side := l₁.map (continuous_const_smul a⁻¹)
  let tail := (l₂.symm.map (continuous_const_smul d⁻¹)).cast hFrom rfl
  let lift := l₀.trans (side.trans tail)
  refine ⟨lift, fun t => ?_⟩
  change p (lift t) = f (((P (leftVertex e)).trans ((orientedEdgePath e).trans (P (rightVertex e)).symm)) t)
  simp only [lift, side, tail, Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.symm_apply]
  split_ifs
  · exact hl₀ _
  · rw [hInv]
    exact hl₁ _
  · rw [hInv]
    exact hl₂ _

#print axioms exists_cwRootRoute_lift
#print axioms exists_cwRoutedEdgeLoop_lift

end WP.Topology.FiniteGraphPI1

/-! Prescribed edge transports give one actual fundamental-group map
through the same graph's true rooted edge words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X] [PreconnectedSpace X]
  [CWComplex.Finite (univ : Set X)]
variable {G : Type*} [Group G]

/-- The original based edge loops evaluate by the assigned edge labels
and the actual root route endpoint transports. No selected tree edge
contributes a generator. -/
theorem exists_cwGraph_edgeTransferHom
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
    (root : Vertex (X := X)) (A : Edge (X := X) → G) :
    let K := cwRootTransfer hhigh root A
    ∃ f : FundamentalGroup X (vertexPoint root) →* G,
      ∀ e : Edge (X := X), f (cwRoutedGenerator (cwRootRoute hhigh root) e) =
        (K (rightVertex e))⁻¹ * A e * K (leftVertex e) := by
  classical
  let T := cwSelectedTreeEdges hhigh root
  let α := {e : Edge (X := X) // e ∉ T}
  let K := cwRootTransfer hhigh root A
  obtain ⟨D, hD⟩ := exists_cwGraph_wedgeReadMap hhigh root
  let f₀ : FreeGroup α →* G := FreeGroup.lift fun e => (K (rightVertex e.val))⁻¹ * A e.val * K (leftVertex e.val)
  refine ⟨f₀.comp D, fun e => ?_⟩
  by_cases he : e ∈ T
  · rw [cwRootRoutedGenerator_tree_eq_one hhigh root e he, map_one,
      cwRootTransfer_tree_compatibility hhigh root A e he, mul_inv_rev]
    group
  · rw [MonoidHom.comp_apply, show D (cwRoutedGenerator (cwRootRoute hhigh root) e) = FreeGroup.of (⟨e, he⟩ : α) from
      hD ⟨e, he⟩]
    exact FreeGroup.lift_apply_of

#print axioms exists_cwGraph_edgeTransferHom

end WP.Topology.FiniteGraphPI1

/-! A graph map followed by a group-valued path assignment is trivial
when its actual edge transports are the coboundary of vertex gauges. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology RelCWComplex

namespace WP.Topology.FiniteGraphPI1
open WP.Topology.LocalPathGeneration

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable [CWComplex (univ : Set X)] [T2Space X] [PreconnectedSpace X] [CWComplex.Finite (univ : Set X)]
variable {G : Type*} [Group G]

/-- Extend the original rooted vertex routes to all points of the same
connected graph, using arbitrary paths only away from the original vertices. -/
def cwRootPathExtension (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
    (root : Vertex (X := X)) (x : X) : Path (vertexPoint root) x :=
  open Classical in
  if h : x ∈ range (vertexPoint (X := X)) then
    (cwRootRoute hhigh root h.choose).cast rfl h.choose_spec.symm
  else (joined_of_cw_preconnected (vertexPoint root) x).somePath

@[simp] theorem cwRootPathExtension_vertex
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
    (root v : Vertex (X := X)) : cwRootPathExtension hhigh root (vertexPoint v) = cwRootRoute hhigh root v := by
  let h : vertexPoint v ∈ range (vertexPoint (X := X)) := mem_range_self v
  rw [cwRootPathExtension, dif_pos h]
  have he : h.choose = v := vertexPoint_injective h.choose_spec
  have hCast {a b : Vertex (X := X)} (e : a = b) (eq : vertexPoint b = vertexPoint a) :
      (cwRootRoute hhigh root a).cast rfl eq = cwRootRoute hhigh root b := by
    subst b; rfl
  exact hCast he h.choose_spec.symm

@[simp] theorem cwRootPathExtension_root
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
    (root : Vertex (X := X)) : cwRootPathExtension hhigh root (vertexPoint root) = Path.refl _ := by
  rw [cwRootPathExtension_vertex, cwRootRoute_self]

private theorem closeClass_symm_eq_inv {Y : Type*} [TopologicalSpace Y] {base : Y}
    (P : ∀ y : Y, Path base y) {x y : Y} (p : Path.Homotopic.Quotient x y) :
    closeClass P p.symm = (closeClass P p)⁻¹ := by
  have he := closeClass_trans P p p.symm
  rw [Path.Homotopic.Quotient.trans_symm, closeClass_refl] at he
  calc
    _ = (closeClass P p.symm * closeClass P p) * (closeClass P p)⁻¹ := by group
    _ = _ := by rw [← he, one_mul]

/-- A true lifted-edge coboundary kills every original loop of the
upstairs graph after taking its given continuous projected path. -/
theorem cwGraph_map_trivial_of_projected_edge_gauges
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
    (root : Vertex (X := X)) (f : C(X,Y))
    (P : ∀ y : Y, Path (f (vertexPoint root)) y) (hP : P (f (vertexPoint root)) = Path.refl _)
    (T : FundamentalGroup Y (f (vertexPoint root)) →* G) (C : Vertex (X := X) → G)
    (hEdge : ∀ e : Edge (X := X),
      T (closeClass P (Path.Homotopic.Quotient.mk ((orientedEdgePath e).map f.continuous))) =
        (C (rightVertex e))⁻¹ * C (leftVertex e)) :
    T.comp (FundamentalGroup.map f (vertexPoint root)) = 1 := by
  let R := cwRootRoute hhigh root
  have hDirected (e : Edge (X := X)) (b : Bool) :
      T (closeClass P (Path.Homotopic.Quotient.mk ((edgeConnector e b (!b)).map f.continuous))) =
        (C (armVertex e (!b)))⁻¹ * C (armVertex e b) := by
    cases b
    · change T (closeClass P (Path.Homotopic.Quotient.mk ((edgeConnector e false true).map f.continuous))) =
        (C (rightVertex e))⁻¹ * C (leftVertex e)
      rw [edgeConnector_forward]
      exact hEdge e
    · rw [Bool.not_true, edgeConnector_reverse, ← Path.map_symm, Path.Homotopic.Quotient.mk_symm, closeClass_symm_eq_inv, map_inv, hEdge]
      change ((C (rightVertex e))⁻¹ * C (leftVertex e))⁻¹ = _
      rw [mul_inv_rev, inv_inv]
      rfl
  have hPrefix (v : Vertex (X := X)) :
      T (closeClass P (Path.Homotopic.Quotient.mk ((R v).map f.continuous))) = (C v)⁻¹ * C root := by
    refine (measure (cwIncidenceGraph.dist root)).wf.induction
      (C := fun w => T (closeClass P (Path.Homotopic.Quotient.mk ((R w).map f.continuous))) =
        (C w)⁻¹ * C root) v ?_
    intro v ih
    by_cases hv : v = root
    · subst v
      change T (closeClass P (Path.Homotopic.Quotient.mk ((cwRootRoute hhigh root root).map f.continuous))) = _
      rw [cwRootRoute_self]
      change T (closeClass P (Path.Homotopic.Quotient.mk (Path.refl (f (vertexPoint root))))) = _
      rw [Path.Homotopic.Quotient.mk_refl, closeClass_refl, map_one, inv_mul_cancel]
    · let e := cwParentEdge hhigh root v hv
      let b := cwParentSide hhigh root v hv
      let u := armVertex e b
      have hTar : armVertex e (!b) = v := cwParent_target hhigh root v hv
      -- The equality is applied only to the target of the final edge.
      change T (closeClass P (Path.Homotopic.Quotient.mk ((cwRootRoute hhigh root v).map f.continuous))) = _
      rw [cwRootRoute_parent hhigh root v hv, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
        closeClass_trans, map_mul, ih u (cwParent_lt hhigh root v hv)]
      rw [Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_cast,
        Path.Homotopic.Quotient.map_cast, closeClass_cast, ← Path.Homotopic.Quotient.mk_map]
      rw [hDirected, hTar]
      dsimp only [u,e,b]
      group
  apply MonoidHom.eq_of_eqOn_dense (cwRoutedGenerator_closure R hhigh)
  rintro _ ⟨e, rfl⟩
  let loop := (R (leftVertex e)).trans ((orientedEdgePath e).trans (R (rightVertex e)).symm)
  have he : cwRoutedGenerator R e = Path.Homotopic.Quotient.mk loop :=
    cwRoutedGenerator_eq_path R e
  have hClose (q : FundamentalGroup Y (f (vertexPoint root))) : closeClass P q = q := by
    have hs : (Path.Homotopic.Quotient.refl (f (vertexPoint root))).symm =
        Path.Homotopic.Quotient.refl (f (vertexPoint root)) := rfl
    simp only [closeClass, hP, Path.Homotopic.Quotient.mk_refl, hs,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  change T (Path.Homotopic.Quotient.map (cwRoutedGenerator R e) f) = 1
  rw [he, ← hClose (Path.Homotopic.Quotient.map _ f), ← Path.Homotopic.Quotient.mk_map]
  dsimp only [loop]
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    closeClass_trans, closeClass_symm_eq_inv, map_mul, map_inv, hPrefix, hEdge]
  group

#print axioms cwGraph_map_trivial_of_projected_edge_gauges

end WP.Topology.FiniteGraphPI1
