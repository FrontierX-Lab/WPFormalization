import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPureCurveGraphPantsPaths
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsCurveCrossings

/-! The actual finite cardinality of geodesic intersections gives the
well-founded argument for curve graph surgery on the original surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint

/-- Geometric intersection number in geodesic position. Identical traces
represent the same unbased curve and are assigned intersection zero. -/
def actualCurveTraceIntersectionCount {Γ : SurfaceGroup}
    (a b : ActualSimpleOriginalCurve Γ) : ℕ := by
  classical
  exact if curveTrace a.val = curveTrace b.val then 0 else
    Nat.card ↥(curveTrace a.val ∩ curveTrace b.val)

variable {R : CofiniteSurfaceGroup}

/-- A pair has zero intersection number precisely when it gives a
trace-preserving step or a genuine disjoint step of the original curve graph. -/
theorem actual_curve_intersection_count_zero_iff
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : ActualSimpleOriginalCurve R.val) :
    actualCurveTraceIntersectionCount a b = 0 ↔ ActualCurveTraceStep a b := by
  classical
  by_cases he : curveTrace a.val = curveTrace b.val
  · simp [actualCurveTraceIntersectionCount,ActualCurveTraceStep,he]
  · have hF := actual_distinct_cuff_trace_intersection_finite l a.val b.val he
    have : Finite ↥(curveTrace a.val ∩ curveTrace b.val) := hF.to_subtype
    have hPositive : 0 < Nat.card ↥(curveTrace a.val ∩ curveTrace b.val) ↔
        ¬ Disjoint (curveTrace a.val) (curveTrace b.val) := by
      rw [Nat.card_pos_iff,not_disjoint_iff_nonempty_inter]
      exact ⟨fun h => h.1.elim (fun z => ⟨z.val,z.property⟩),
        fun ⟨z,hz⟩ => ⟨⟨⟨z,hz⟩⟩,inferInstance⟩⟩
    simp only [actualCurveTraceIntersectionCount,ActualCurveTraceStep,he,ite_false,false_or]
    constructor
    · intro h
      by_contra hDisjoint
      have hh := hPositive.mpr hDisjoint
      omega
    · intro h
      by_contra hNonzero
      exact (hPositive.mp (Nat.pos_of_ne_zero hNonzero)) h

/-- Each successful original surgery can be iterated with the exact finite
intersection count until the target curve is reached. -/
theorem actual_curve_paths_of_intersection_descent
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hDescent : ∀ a b : ActualSimpleOriginalCurve R.val,
      0 < actualCurveTraceIntersectionCount a b →
      ∃ c : ActualSimpleOriginalCurve R.val,
        Relation.ReflTransGen ActualCurveTraceStep a c ∧
        actualCurveTraceIntersectionCount c b < actualCurveTraceIntersectionCount a b)
    (a b : ActualSimpleOriginalCurve R.val) :
    Relation.ReflTransGen ActualCurveTraceStep a b := by
  let d (c : ActualSimpleOriginalCurve R.val) := actualCurveTraceIntersectionCount c b
  induction a using (measure d).wf.induction with
  | h a ih =>
    by_cases hz : d a = 0
    · exact Relation.ReflTransGen.single ((actual_curve_intersection_count_zero_iff l a b).mp hz)
    · obtain ⟨c,hc,hd⟩ := hDescent a b (Nat.pos_of_ne_zero hz)
      exact hc.trans (ih c hd)

end WP.V5.BoundaryRelabelProposal
