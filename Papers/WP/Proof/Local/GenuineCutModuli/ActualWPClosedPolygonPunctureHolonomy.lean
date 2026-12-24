import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedPolygonPuncturedGraph
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedPolygonSignedWord
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPNativeGraphWindingMap

/-! Any assigned generator holonomies give an actual representation of the
canonical punctured polygon, with exact readout at the original marked arcs. -/

noncomputable section

namespace WP.Topology.CanonicalOrientableEuler

open LeanEval.Topology.ClassificationOfSurfaces
open WP.Topology.CanonicalOrientableBoundary
open Set _root_.Topology
open Hatcher
open WP.Topology.RationalNativeGraph

local instance closedVertexTopology : TopologicalSpace (Vertex 0) := ⊥
local instance closedVertexDiscrete : DiscreteTopology (Vertex 0) := ⟨rfl⟩
local instance closedEdgeTopology (p : ℕ) : TopologicalSpace (Edge p 0) := ⊥
local instance closedEdgeDiscrete (p : ℕ) : DiscreteTopology (Edge p 0) := ⟨rfl⟩

private theorem actualClosedPolygonGraphVertex_eq_none (v : Vertex 0) : v = none := by
  cases v with
  | none => rfl
  | some i => exact Fin.elim0 i

/-- The single canonical vertex of the true marked closed polygon graph. -/
def actualClosedPolygonGraphRoot (p : ℕ) (hp : 1 ≤ p) : skeleton p 0 :=
  RationalNativeGraph.vertex (graphData p 0 (.inl hp)) none

def actualClosedPolygonPuncturedRoot (p : ℕ) (hp : 1 ≤ p) : ActualClosedPuncturedPolygon p :=
  actualClosedPolygonGraphInclusion p hp (actualClosedPolygonGraphRoot p hp)

/-- The positively oriented canonical edge traversed at the actual graph root. -/
def actualClosedPolygonGraphEdgeLoop (p : ℕ) (hp : 1 ≤ p) (e : Edge p 0) :
    Path (actualClosedPolygonGraphRoot p hp) (actualClosedPolygonGraphRoot p hp) where
  toFun := RationalNativeGraph.arc (graphData p 0 (.inl hp)) e
  continuous_toFun := RationalNativeGraph.continuous_arc (graphData p 0 (.inl hp)) e
  source' := by
    rw [← start_value]
    exact congrArg (RationalNativeGraph.vertex _) (actualClosedPolygonGraphVertex_eq_none _)
  target' := by
    rw [← finish_value]
    exact congrArg (RationalNativeGraph.vertex _) (actualClosedPolygonGraphVertex_eq_none _)

def actualClosedPolygonOriginalEdgeLoop (p : ℕ) (hp : 1 ≤ p) (e : Edge p 0) :
    Path (actualClosedPolygonPuncturedRoot p hp) (actualClosedPolygonPuncturedRoot p hp) :=
  (actualClosedPolygonGraphEdgeLoop p hp e).map (actualClosedPolygonGraphInclusion p hp).continuous

private theorem actualClosedPolygonRadialRetraction_inclusion
    (p : ℕ) (hp : 1 ≤ p) (x : skeleton p 0) :
    actualClosedPolygonRadialRetraction p hp (actualClosedPolygonGraphInclusion p hp x) = x :=
  Subtype.ext (actualClosedPolygonRadial_keeps_graph p hp 1 x.val x.property)

/-- The wedge of true original edge circles reads the punctured polygon. -/
def actualClosedPolygonPunctureWindingMap (p : ℕ) (hp : 1 ≤ p) :
    C(ActualClosedPuncturedPolygon p, ActualNativeGraphWedge (Edge p 0)) := by
  let := orientable_quotient_t2 p 0 (.inl hp)
  exact (actualNativeGraphWindingMap (graphData p 0 (.inl hp))).comp
    (actualClosedPolygonRadialRetraction p hp)

theorem actualClosedPolygonPunctureWindingMap_root (p : ℕ) (hp : 1 ≤ p) :
    actualClosedPolygonPunctureWindingMap p hp (actualClosedPolygonPuncturedRoot p hp) =
      actualNativeGraphWedgeBase (Edge p 0) := by
  let := orientable_quotient_t2 p 0 (.inl hp)
  change actualNativeGraphWindingMap (graphData p 0 (.inl hp))
    (actualClosedPolygonRadialRetraction p hp
      (actualClosedPolygonGraphInclusion p hp (actualClosedPolygonGraphRoot p hp))) = _
  rw [actualClosedPolygonRadialRetraction_inclusion]
  exact actualNativeGraphWindingMap_vertex (graphData p 0 (.inl hp)) none

/-- The assigned genuine edge holonomies are a group homomorphism on the
actual punctured polygon fundamental group. -/
def actualClosedPolygonPunctureHolonomy {G : Type*} [Group G]
    (p : ℕ) (hp : 1 ≤ p) (assignment : Edge p 0 → G) :
    FundamentalGroup (ActualClosedPuncturedPolygon p)
      (actualClosedPolygonPuncturedRoot p hp) →* G :=
  (FreeGroup.lift assignment).comp
    (fundamentalGroupEquivWedgeCircles.toMonoidHom.comp
      (FundamentalGroup.mapOfEq (actualClosedPolygonPunctureWindingMap p hp)
        (actualClosedPolygonPunctureWindingMap_root p hp)))

theorem actualClosedPolygonPunctureHolonomy_edge {G : Type*} [Group G]
    (p : ℕ) (hp : 1 ≤ p) (assignment : Edge p 0 → G) (e : Edge p 0) :
    actualClosedPolygonPunctureHolonomy p hp assignment
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (actualClosedPolygonOriginalEdgeLoop p hp e))) = assignment e := by
  let := orientable_quotient_t2 p 0 (.inl hp)
  let F := actualClosedPolygonPunctureWindingMap p hp
  let base := actualNativeGraphWedgeBase (Edge p 0)
  let inc : C(_root_.Circle, ActualNativeGraphWedge (Edge p 0)) :=
    ⟨PointedWedge.inclusion (fun _ => (1 : _root_.Circle)) e,
      PointedWedge.continuous_inclusion (fun _ => (1 : _root_.Circle)) e⟩
  have hb : F (actualClosedPolygonPuncturedRoot p hp) = base :=
    actualClosedPolygonPunctureWindingMap_root p hp
  have hInc : inc 1 = base := PointedWedge.inclusion_basepoint _ _
  have hLoop : ((actualClosedPolygonOriginalEdgeLoop p hp e).map F.continuous).cast
      hb.symm hb.symm =
        ((Hatcher.Circle.loopOfInt 1).map inc.continuous).cast hInc.symm hInc.symm := by
    ext t
    let a : skeleton p 0 := RationalNativeGraph.arc (graphData p 0 (.inl hp)) e t
    let W : C(skeleton p 0, ActualNativeGraphWedge (Edge p 0)) :=
      actualNativeGraphWindingMap (graphData p 0 (.inl hp))
    change W (actualClosedPolygonRadialRetraction p hp (actualClosedPolygonGraphInclusion p hp a)) =
      actualNativeGraphWinding e t
    calc
      _ = W a := congrArg (fun x : skeleton p 0 => W x)
        (actualClosedPolygonRadialRetraction_inclusion p hp a)
      _ = _ := actualNativeGraphWindingMap_arc (graphData p 0 (.inl hp)) e t
  have hMap : Path.Homotopic.Quotient.mk (((Hatcher.Circle.loopOfInt 1).map inc.continuous).cast
      hInc.symm hInc.symm) = (FundamentalGroup.mapOfEq inc hInc)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Hatcher.Circle.loopOfInt 1))) := by
    rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map,
      FundamentalGroup.mapOfEq_apply]
  have hW := fundamentalGroupEquivWedgeCircles_inclusion_loopOfInt e 1
  change (FreeGroup.lift assignment) (fundamentalGroupEquivWedgeCircles
    ((FundamentalGroup.mapOfEq F hb) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (actualClosedPolygonOriginalEdgeLoop p hp e))))) = _
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast, hLoop, hMap]
  have hRead : fundamentalGroupEquivWedgeCircles ((FundamentalGroup.mapOfEq inc hInc)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Hatcher.Circle.loopOfInt 1)))) =
        FreeGroup.of e := by
    change fundamentalGroupEquivWedgeCircles
      ((FundamentalGroup.mapOfEq
        (⟨PointedWedge.inclusion (fun _ : Edge p 0 => (1 : _root_.Circle)) e,
          PointedWedge.continuous_inclusion (fun _ : Edge p 0 => (1 : _root_.Circle)) e⟩ :
          C(_root_.Circle, PointedWedge (fun _ : Edge p 0 => _root_.Circle)
            (fun _ => (1 : _root_.Circle))))
        (PointedWedge.inclusion_basepoint (fun _ : Edge p 0 => (1 : _root_.Circle)) e))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Hatcher.Circle.loopOfInt 1)))) = _
    exact hW.trans (zpow_one (FreeGroup.of e))
  rw [hRead, FreeGroup.lift_apply_of]

/-- The holonomy representation on the actual puncture reads the two genuine marked handles. -/
theorem actualClosedPolygonPunctureHolonomy_handleAssignments {G : Type*} [Group G]
    (p : ℕ) (hp : 1 ≤ p) (A B : Fin p → G) (k : Fin p) :
    let ρ := actualClosedPolygonPunctureHolonomy p hp (actualClosedPolygonHandleAssignments A B)
    ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (actualClosedPolygonOriginalEdgeLoop p hp (.a k)))) = A k ∧
    ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (actualClosedPolygonOriginalEdgeLoop p hp (.b k)))) = B k := by
  dsimp only
  constructor
  · exact actualClosedPolygonPunctureHolonomy_edge p hp _ (.a k)
  · exact actualClosedPolygonPunctureHolonomy_edge p hp _ (.b k)

end WP.Topology.CanonicalOrientableEuler
