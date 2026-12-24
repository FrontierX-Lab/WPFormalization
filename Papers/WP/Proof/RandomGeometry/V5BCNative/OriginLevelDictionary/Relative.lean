import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginLevelDictionary.Levels
import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginCactusProposal.Target

/-! OWN exact height/label gauge algebra on the SAME finite realization.
The still-uninhabited external finite-cactus proposition is an explicit normal
premise, not asserted here. Its consumption does not identify the base point. -/
noncomputable section
namespace WP.V5.Brownian.BC.OriginLevelDictionary
open Common OriginCactusProposal
open WP.V5.Brownian.BC.Geometry

def relativeOriginHeight (t : FiniteTree) (R : FiniteRealization t)
    (b p : GluedSurface (.inl t) R.geometry.regular.metric) : ℝ :=
  finiteSignedOriginDistance t R p-finiteSignedOriginDistance t R b

/-- This correction is retained, not silently set to zero by identifying
Penner midpoint with the primary's furthest point. -/
def physicalLabelOffset (t : FiniteTree) (R : FiniteRealization t)
    (b : GluedSurface (.inl t) R.geometry.regular.metric) : ℝ :=
  finitePhysicalEdgeLevel t R (rootVertex (.inl t))-finiteSignedOriginDistance t R b

lemma actual_relative_base_zero (t : FiniteTree) (R : FiniteRealization t)
    (b : GluedSurface (.inl t) R.geometry.regular.metric) :
    relativeOriginHeight t R b b=0 := sub_self _

lemma actual_relative_edge_gap (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (b p : GluedSurface (.inl t.val) R.geometry.regular.metric) (v : Vertex (.inl t.val)) :
    relativeOriginHeight t.val R b p-
      (incomingLabel (.inl t.val) v/2+physicalLabelOffset t.val R b)=
      finiteSignedOriginDistance t.val R p-finitePhysicalEdgeLevel t.val R v := by
  rw [actual_physical_edge_level t R v]
  unfold relativeOriginHeight physicalLabelOffset
  ring

lemma actual_relative_cactus (hBC : PriorFiniteCactusTarget) (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (b : GluedSurface (.inl t.val) R.geometry.regular.metric)
    (a : List Bool) (v : Vertex (.inl t.val)) (hv : v.val=some a)
    (u w : Vertex (.inl t.val))
    (hu : ¬(∃ p : List Bool, u.val=some p ∧ a.IsPrefix p))
    (hw : ∃ p : List Bool, w.val=some p ∧ a.IsPrefix p) (z q : Triangle) :
    max 0 (relativeOriginHeight t.val R b (pieceMap (.inl t.val) R.geometry.regular.metric u z)-
      (incomingLabel (.inl t.val) v/2+physicalLabelOffset t.val R b))+
    max 0 (relativeOriginHeight t.val R b (pieceMap (.inl t.val) R.geometry.regular.metric w q)-
      (incomingLabel (.inl t.val) v/2+physicalLabelOffset t.val R b)) ≤
      dist (pieceMap (.inl t.val) R.geometry.regular.metric u z)
        (pieceMap (.inl t.val) R.geometry.regular.metric w q) := by
  rw [actual_relative_edge_gap,actual_relative_edge_gap]
  exact (hBC t R).2 a v hv u w hu hw z q

lemma actual_relative_height_lower (hBC : PriorFiniteCactusTarget) (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (b p : GluedSurface (.inl t.val) R.geometry.regular.metric)
    (D : ℝ) (hD : dist p b≤D) : -D≤relativeOriginHeight t.val R b p := by
  have hh := (hBC t R).1.dist_le_mul p b
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hh
  have ha := (abs_le.mp (hh.trans hD)).1
  exact ha

end WP.V5.Brownian.BC.OriginLevelDictionary
