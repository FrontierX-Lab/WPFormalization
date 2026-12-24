import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualAxisCornerPaths
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualShorterSurgeryCuffArc
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCornerLoopStraightening
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCornerIntersectionDescent

/-! Actual shorter corner surgery on the old cuff, on one fixed original
cofinite surface and with the written physical deck at the closing endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function unitInterval
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel SubgroupLoops

variable {R : CofiniteSurfaceGroup}

local notation "π₀" => projection R.val

/-- The actual shortened corner keeps both literal axis arms and the
intersection budget, as well as its exact standard lift. -/
structure ActualShorterCuffCorner (l : SL2Lift (Deck R.val))
    (a b : ActualSimpleOriginalCurve R.val) (s t : ℝ) where
  u : ℝ
  v : ℝ
  K : Finset (OrbitSurface R.val)
  distinct : u ≠ v
  liftAtJoin : l.group
  F : C(I, ℍ)
  ending : l.group
  end_eq : F 1 = (ending : SL(2, ℝ)) • F 0
  simple : (projectedLoop l.group F ending end_eq).Simple
  first_arm : ∀ z : I, z.val ≤ 1 / 2 → F z = b.val.axis (s + 2 * z.val * (t - s))
  second_arm : ∀ z : I, 1 / 2 ≤ z.val →
    F z = (liftAtJoin : SL(2, ℝ)) • a.val.axis (u + (2 * z.val - 1) * (v - u))
  join_eq : (liftAtJoin : SL(2, ℝ)) • a.val.axis u = b.val.axis t
  count_mem : ∀ z ∈ uIoo u v, π₀ (a.val.axis z) ∈ curveTrace b.val → π₀ (a.val.axis z) ∈ K
  budget : 2 * K.card + 2 ≤ actualCurveTraceIntersectionCount a b

/-- Consecutive crossings on the actual target give the shorter original
cuff corner without changing the lift of the target segment. -/
theorem exists_actual_shorter_cuff_corner
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : ActualSimpleOriginalCurve R.val) (hNe : curveTrace a.val ≠ curveTrace b.val)
    (s t : ℝ) (hst : s < t) (hShort : t < s + b.val.period)
    (hS : π₀ (b.val.axis s) ∈ curveTrace a.val)
    (hT : π₀ (b.val.axis t) ∈ curveTrace a.val)
    (hAway : Disjoint ((π₀ ∘ b.val.axis) '' Ioo s t) (curveTrace a.val))
    (hInj : InjOn (π₀ ∘ b.val.axis) (Icc s t)) :
    Nonempty (ActualShorterCuffCorner l a b s t) := by
  have hDistinct : π₀ (b.val.axis t) ≠ π₀ (b.val.axis s) :=
    fun h => hst.ne' (hInj ⟨hst.le,le_rfl⟩ ⟨le_rfl,hst.le⟩ h)
  obtain ⟨u,v,K,hu,hv,hDifferent,hSmall,hCount,hBudget⟩ :=
    exists_actual_shorter_surgery_cuff_arc l a b hNe _ _ hDistinct
      ⟨hT,mem_image_of_mem _ (mem_range_self t)⟩
      ⟨hS,mem_image_of_mem _ (mem_range_self s)⟩
  obtain ⟨δ,F,d,hD,hSimple,hFirst,hSecond,hAlign⟩ :=
    exists_actual_two_axis_corner_loop l a b s t u v hst hShort hDifferent hSmall hu hv hAway
  refine ⟨⟨u,v,K,?_,δ,F,d,hD,hSimple,hFirst,hSecond,hAlign,hCount,hBudget⟩⟩
  exact fun h => abs_pos.mp hDifferent (sub_eq_zero.mpr h.symm)

private theorem original_intersection_count_comm (a b : ActualSimpleOriginalCurve R.val) :
    actualCurveTraceIntersectionCount a b = actualCurveTraceIntersectionCount b a := by
  classical
  by_cases h : curveTrace a.val = curveTrace b.val
  · simp [actualCurveTraceIntersectionCount,h]
  · simp only [actualCurveTraceIntersectionCount,h,Ne.symm h,ite_false]
    rw [inter_comm]

/-- Straightening a genuine hyperbolic shorter corner gives at most one
new hit with the old cuff and strictly reduces the number of target hits. -/
theorem actual_shorter_cuff_corner_straightens_to_descent_and_period
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : ActualSimpleOriginalCurve R.val) (s t : ℝ) (hst : s < t)
    (hAway : Disjoint ((π₀ ∘ b.val.axis) '' Ioo s t) (curveTrace a.val))
    (J : ActualShorterCuffCorner l a b s t)
    (hHyp : 2 < |Matrix.trace (J.ending : SL(2, ℝ)).val|) :
    ∃ (c : ActualSimpleOriginalCurve R.val) (G : C(ℝ, ℍ)),
      c.val.deck = l.equivalence J.ending ∧
      (∀ r, G (r + 1) = (c.val.deck : PSL2) • G r) ∧
      (∀ r ∈ Icc (0 : ℝ) (1 / 2), G r = b.val.axis (s + 2 * r * (t - s))) ∧
      (∀ r ∈ Icc (1 / 2 : ℝ) 1, G r = (l.equivalence J.liftAtJoin : PSL2) • a.val.axis
        (J.u + (2 * r - 1) * (J.v - J.u))) ∧
      actualCurveTraceIntersectionCount c a ≤ 1 ∧
      actualCurveTraceIntersectionCount c b < actualCurveTraceIntersectionCount a b := by
  let f := projectedLoop l.group J.F J.ending J.end_eq
  obtain ⟨c,G,hDeck,hG,hPoints⟩ := actual_simple_primitive_axis_with_original_loop_period l
    f J.simple J.F (fun _ => rfl) J.ending J.end_eq hHyp
  have hFirst (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 / 2)) :
      G r = b.val.axis (s + 2 * r * (t - s)) := by
    let z : I := ⟨r,⟨hr.1,by linarith [hr.2]⟩⟩
    exact (hPoints z).trans (J.first_arm z hr.2)
  have hSecond (r : ℝ) (hr : r ∈ Icc (1 / 2 : ℝ) 1) :
      G r = (l.equivalence J.liftAtJoin : PSL2) • a.val.axis
        (J.u + (2 * r - 1) * (J.v - J.u)) := by
    let z : I := ⟨r,⟨by linarith [hr.1],hr.2⟩⟩
    exact (hPoints z).trans ((J.second_arm z hr.1).trans (lift_action _ l _ _).symm)
  have hBound := actual_corner_axis_intersections_with_cuff_le_one a b c G hG
    (l.equivalence J.liftAtJoin) s t J.u J.v hst hFirst hSecond hAway
  have hDifferent : curveTrace c.val ≠ curveTrace b.val := by
    intro hSame
    have hEq : actualCurveTraceIntersectionCount c a = actualCurveTraceIntersectionCount b a := by
      unfold actualCurveTraceIntersectionCount
      rw [hSame]
    rw [hEq,original_intersection_count_comm b a] at hBound
    have h := J.budget
    omega
  have hSimple : InjOn (π₀ ∘ G) (Ico 0 1) := by
    intro x hx y hy hxy
    let x' : I := ⟨x,⟨hx.1,hx.2.le⟩⟩
    let y' : I := ⟨y,⟨hy.1,hy.2.le⟩⟩
    have h : f.map x' = f.map y' := by
      let e := WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l
      apply e.injective
      change π₀ (J.F x') = π₀ (J.F y')
      rw [← hPoints x',← hPoints y']
      exact hxy
    exact congrArg Subtype.val (J.simple ⟨hx.1,hx.2⟩ ⟨hy.1,hy.2⟩ h)
  exact ⟨c,G,hDeck,hG,hFirst,hSecond,hBound,
    actual_corner_axis_strict_intersection_descent a b c hDifferent G hG
    hSimple (l.equivalence J.liftAtJoin) s t J.u J.v J.distinct J.K hFirst hSecond
    J.count_mem J.budget⟩

/-- Straightening a genuine hyperbolic shorter corner gives at most one
new hit with the old cuff and strictly reduces the number of target hits. -/
theorem actual_shorter_cuff_corner_straightens_to_descent
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : ActualSimpleOriginalCurve R.val) (s t : ℝ) (hst : s < t)
    (hAway : Disjoint ((π₀ ∘ b.val.axis) '' Ioo s t) (curveTrace a.val))
    (J : ActualShorterCuffCorner l a b s t)
    (hHyp : 2 < |Matrix.trace (J.ending : SL(2, ℝ)).val|) :
    ∃ c : ActualSimpleOriginalCurve R.val, c.val.deck = l.equivalence J.ending ∧
      actualCurveTraceIntersectionCount c a ≤ 1 ∧
      actualCurveTraceIntersectionCount c b < actualCurveTraceIntersectionCount a b := by
  obtain ⟨c,_,hDeck,_,_,_,hUpper,hDesc⟩ :=
    actual_shorter_cuff_corner_straightens_to_descent_and_period l a b s t hst hAway J hHyp
  exact ⟨c,hDeck,hUpper,hDesc⟩

end WP.V5.BoundaryRelabelProposal
