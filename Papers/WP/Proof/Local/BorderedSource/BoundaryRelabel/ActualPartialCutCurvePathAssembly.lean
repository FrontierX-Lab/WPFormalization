import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPartialCutSingleHitPath
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSameSpectatorPantsPaths

/-! The curve-path induction uses the literal intersection number, then
the actual rank-one A/S fibres give the original pants paths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "m" => pantsDimension g n

include l in
/-- Original surgery above one intersection completes induction on the
actual intersection count. A single intersection already has an original path. -/
theorem actual_partial_cut_curve_paths_of_higher_intersection_surgery
    (A : Finset (Set (OrbitSurface R.val))) (D : ReferencePants R P g)
    (hD : A ⊆ originalPantsCurveTraces D) (hRank : A.card + 2 ≤ m)
    (hSurgery : ∀ a b : ActualSimpleCurveApartFrom A,
      2 ≤ actualCurveTraceIntersectionCount a.val b.val →
      ∃ c : ActualSimpleCurveApartFrom A,
        actualCurveTraceIntersectionCount a.val c.val <
          actualCurveTraceIntersectionCount a.val b.val ∧
        actualCurveTraceIntersectionCount c.val b.val <
          actualCurveTraceIntersectionCount a.val b.val)
    (a b : ActualSimpleCurveApartFrom A) :
    Relation.ReflTransGen (fun x y : ActualSimpleCurveApartFrom A =>
      ActualCurveTraceStep x.val y.val) a b := by
  let rel (x y : ActualSimpleCurveApartFrom A) := ActualCurveTraceStep x.val y.val
  let hits (x y : ActualSimpleCurveApartFrom A) := actualCurveTraceIntersectionCount x.val y.val
  have hAll : ∀ k, ∀ x y : ActualSimpleCurveApartFrom A,
      hits x y = k → Relation.ReflTransGen rel x y := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x y hk
      by_cases hZero : k = 0
      · have hStep : rel x y := (actual_curve_intersection_count_zero_iff l x.val y.val).mp
          (hk.trans hZero)
        exact Relation.ReflTransGen.single hStep
      by_cases hOne : k = 1
      · exact actual_partial_cut_single_hit_curve_path l A D hD hRank x y (hk.trans hOne)
      have hTwo : 2 ≤ hits x y := by omega
      obtain ⟨c,hxc,hcy⟩ := hSurgery x y hTwo
      exact (ih (hits x c) (hxc.trans_eq hk) x c rfl).trans
        (ih (hits c y) (hcy.trans_eq hk) c y rfl)
  exact hAll (hits a b) a b rfl

/-- The geometric paths of original pants decompositions follow from
only the original higher-intersection surgery in the retained cut. -/
theorem actual_reference_pants_paths_of_higher_intersection_surgery
    (hSurgery : ∀ (A : Finset (Set (OrbitSurface R.val))) (D : ReferencePants R P g),
      A ⊆ originalPantsCurveTraces D → A.card + 2 ≤ m →
      ∀ a b : ActualSimpleCurveApartFrom A,
        2 ≤ actualCurveTraceIntersectionCount a.val b.val →
        ∃ c : ActualSimpleCurveApartFrom A,
          actualCurveTraceIntersectionCount a.val c.val <
            actualCurveTraceIntersectionCount a.val b.val ∧
          actualCurveTraceIntersectionCount c.val b.val <
            actualCurveTraceIntersectionCount a.val b.val)
    (A : Finset (Set (OrbitSurface R.val))) (D E : ReferencePants R P g)
    (hD : A ⊆ originalPantsCurveTraces D) (hE : A ⊆ originalPantsCurveTraces E) :
    Relation.ReflTransGen (OriginalGeometricPantsMove l) D E :=
  actual_geometric_pants_paths_by_partial_cut_induction l
    (fun B F hF hRank => actual_partial_cut_curve_paths_of_higher_intersection_surgery
      l B F hF hRank (hSurgery B F hF hRank))
    (fun B F H hRank hF hH => actual_reference_pants_paths_over_rank_one_partial_cut
      l B F H hRank hF hH) A D E hD hE

end WP.V5.BoundaryRelabelProposal
