import Hatcher.VanKampen.WedgeCircles
import Papers.WP.Proof.Topology.FiniteNativeGraphQuotient

/-! The actual finite native graph reads each original oriented edge
as its labelled winding-one circle. -/

noncomputable section

namespace WP.Topology.RationalNativeGraph

open Hatcher Set _root_.Topology

variable {X V J : Type} [TopologicalSpace X] (d : Data X V J)

abbrev ActualNativeGraphWedge (J : Type) :=
  PointedWedge (fun _ : J => _root_.Circle) (fun _ => (1 : _root_.Circle))

def actualNativeGraphWedgeBase (J : Type) : ActualNativeGraphWedge J :=
  PointedWedge.basepoint (fun _ : J => (1 : _root_.Circle))

/-- The true positive parameter of an original edge winds once around
its labelled circle, with both endpoints at the same wedge point. -/
def actualNativeGraphWinding (j : J) (t : unitInterval) : ActualNativeGraphWedge J :=
  PointedWedge.inclusion (fun _ : J => (1 : _root_.Circle)) j (Hatcher.Circle.loopOfInt 1 t)

theorem actualNativeGraphWinding_endpoint (j : J) (t : unitInterval) (ht : t = 0 ∨ t = 1) :
    actualNativeGraphWinding j t = actualNativeGraphWedgeBase J := by
  unfold actualNativeGraphWinding actualNativeGraphWedgeBase
  rcases ht with rfl | rfl
  · rw [Path.source, PointedWedge.inclusion_basepoint]
  · rw [Path.target, PointedWedge.inclusion_basepoint]

private def actualNativeGraphWindingParameters :
    Parameters (V := V) (J := J) → ActualNativeGraphWedge J :=
  Sum.elim (fun _ => actualNativeGraphWedgeBase J) (fun q => actualNativeGraphWinding q.1 q.2)

private theorem actualNativeGraphWindingParameters_fiber :
    ∀ u v : Parameters (V := V) (J := J), parameterMap d u = parameterMap d v →
      actualNativeGraphWindingParameters u = actualNativeGraphWindingParameters v := by
  intro u v h
  rcases u with k | ⟨i, s⟩ <;> rcases v with l | ⟨j, t⟩
  · rfl
  · change actualNativeGraphWedgeBase J = actualNativeGraphWinding j t
    exact (actualNativeGraphWinding_endpoint j t
      ((arc_mem_vertexSet_iff d j t).mp ⟨k, h⟩)).symm
  · change actualNativeGraphWinding i s = actualNativeGraphWedgeBase J
    exact actualNativeGraphWinding_endpoint i s
      ((arc_mem_vertexSet_iff d i s).mp ⟨l, h.symm⟩)
  · change arc d i s = arc d j t at h
    change actualNativeGraphWinding i s = actualNativeGraphWinding j t
    by_cases ht : t = 0 ∨ t = 1
    · have hs : s = 0 ∨ s = 1 := by
        apply (arc_mem_vertexSet_iff d i s).mp
        rw [h]
        exact (arc_mem_vertexSet_iff d j t).mpr ht
      rw [actualNativeGraphWinding_endpoint i s hs, actualNativeGraphWinding_endpoint j t ht]
    · have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 (fun he =>
        ht (.inl (Subtype.ext he.symm)))
      have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun he =>
        ht (.inr (Subtype.ext he)))
      obtain ⟨rfl, rfl⟩ := d.fibers i j s t h0 h1 (congrArg Subtype.val h)
      rfl

variable [TopologicalSpace V] [DiscreteTopology V]
variable [TopologicalSpace J] [DiscreteTopology J]
variable [Finite V] [Finite J] [T2Space X]

/-- The actual graph readout obtained by descending its genuine finite edge
parameters through their original closed-interval quotient. -/
def actualNativeGraphWindingMap : C(Space d, ActualNativeGraphWedge J) where
  toFun := descend (parameterMap d) (parameterMap_surjective d) actualNativeGraphWindingParameters
    (actualNativeGraphWindingParameters_fiber d)
  continuous_toFun := by
    have hp : Continuous (actualNativeGraphWindingParameters (V := V) (J := J)) := by
      apply continuous_sumElim.mpr
      refine ⟨continuous_const, continuous_prod_of_discrete_left.mpr ?_⟩
      intro j
      exact (PointedWedge.continuous_inclusion (fun _ : J => (1 : _root_.Circle)) j).comp
        (Hatcher.Circle.loopOfInt 1).continuous
    exact continuous_descend (parameterMap d) (parameterMap_quotient d) _
      (actualNativeGraphWindingParameters_fiber d) hp

theorem actualNativeGraphWindingMap_vertex (k : V) :
    actualNativeGraphWindingMap d (vertex d k) = actualNativeGraphWedgeBase J :=
  descend_comp (parameterMap d) (parameterMap_surjective d) _
    (actualNativeGraphWindingParameters_fiber d) (.inl k)

theorem actualNativeGraphWindingMap_arc (j : J) (t : unitInterval) :
    actualNativeGraphWindingMap d (arc d j t) = actualNativeGraphWinding j t :=
  descend_comp (parameterMap d) (parameterMap_surjective d) _
    (actualNativeGraphWindingParameters_fiber d) (.inr (j, t))

end WP.Topology.RationalNativeGraph
