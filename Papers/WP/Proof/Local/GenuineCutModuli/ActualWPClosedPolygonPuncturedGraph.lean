import Mathlib.Topology.Homotopy.Equiv
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedPolygonRadialContinuity

/-! The canonical punctured closed polygon has its genuine marked
word graph as a deformation retract. -/

noncomputable section

namespace WP.Topology.CanonicalOrientableEuler

open LeanEval.Topology.ClassificationOfSurfaces
open Set Metric _root_.Topology

private theorem actualClosedPolygonCenter_not_mem_graph (p : ℕ) (hp : 1 ≤ p) :
    actualClosedPolygonCenter p ∉ skeleton p 0 := by
  change Quot.mk (OrientableRel p 0) (⟨0, by simp⟩ : Complex.ClosedUnitDisc) ∉ skeleton p 0
  rw [quotient_mem_skeleton p 0 (.inl hp)]
  change ‖(0 : ℂ)‖ ≠ 1
  simp

/-- The actual boundary graph lies in the canonical punctured polygon. -/
def actualClosedPolygonGraphInclusion (p : ℕ) (hp : 1 ≤ p) :
    C(skeleton p 0, ActualClosedPuncturedPolygon p) where
  toFun x := ⟨x.val, fun he => actualClosedPolygonCenter_not_mem_graph p hp (he ▸ x.property)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The genuine radial endpoint gives the original edge graph. -/
def actualClosedPolygonRadialRetraction (p : ℕ) (hp : 1 ≤ p) :
    C(ActualClosedPuncturedPolygon p, skeleton p 0) where
  toFun x := ⟨actualClosedPolygonRadial p hp 1 x.val,
    actualClosedPolygonRadial_at_one_mem_graph p hp x.val x.property⟩
  continuous_toFun :=
    ((actualClosedPolygonRadial_continuous_puncture p hp).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _

/-- The literal original radial deformation is through maps of the same puncture. -/
def actualClosedPolygonRadialHomotopy (p : ℕ) (hp : 1 ≤ p) :
    ContinuousMap.Homotopy (ContinuousMap.id (ActualClosedPuncturedPolygon p))
      ((actualClosedPolygonGraphInclusion p hp).comp
        (actualClosedPolygonRadialRetraction p hp)) where
  toFun u := ⟨actualClosedPolygonRadial p hp u.1 u.2.val,
    actualClosedPolygonRadial_avoids_center p hp u.1 u.2.val u.2.property⟩
  continuous_toFun := (actualClosedPolygonRadial_continuous_puncture p hp).subtype_mk _
  map_zero_left x := Subtype.ext (actualClosedPolygonRadial_at_zero p hp x.val)
  map_one_left _ := rfl

/-- At every time the homotopy fixes all original marked edges pointwise. -/
theorem actualClosedPolygonRadialHomotopy_fixes_graph (p : ℕ) (hp : 1 ≤ p)
    (t : unitInterval) (x : skeleton p 0) :
    actualClosedPolygonRadialHomotopy p hp (t, actualClosedPolygonGraphInclusion p hp x) =
      actualClosedPolygonGraphInclusion p hp x :=
  Subtype.ext (actualClosedPolygonRadial_keeps_graph p hp t x.val x.property)

/-- The actual punctured polygon is homotopy equivalent to its original graph,
with the prescribed marking inclusion as the inverse. -/
def actualClosedPolygonPuncturedGraphEquiv (p : ℕ) (hp : 1 ≤ p) :
    ContinuousMap.HomotopyEquiv (ActualClosedPuncturedPolygon p) (skeleton p 0) where
  toFun := actualClosedPolygonRadialRetraction p hp
  invFun := actualClosedPolygonGraphInclusion p hp
  left_inv := ⟨(actualClosedPolygonRadialHomotopy p hp).symm⟩
  right_inv := by
    have h : (actualClosedPolygonRadialRetraction p hp).comp
        (actualClosedPolygonGraphInclusion p hp) = ContinuousMap.id (skeleton p 0) := by
      exact ContinuousMap.ext (fun x =>
        Subtype.ext (actualClosedPolygonRadial_keeps_graph p hp 1 x.val x.property))
    exact h.symm ▸ ContinuousMap.Homotopic.refl _

end WP.Topology.CanonicalOrientableEuler
