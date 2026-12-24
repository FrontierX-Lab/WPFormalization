import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualReturningCornerTightening
import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryLabels
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualEitherSurgeryArcBudget
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCornerLoopStraightening
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCornerIntersectionDescent

/-! The certified original corner in a signed chamber strictly decreases
the true pair intersection count, for either selected original cuff arm. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology unitInterval
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial Axial.Classification
open SubgroupLoops

variable {R : CofiniteSurfaceGroup}

local notation "π₀" => projection R.val

set_option maxHeartbeats 1350000 in
-- Two physical lift half-intervals and the same original chamber control the actual pair count.
/-- Read the strict target-count decrease of the exact original corner.
The full old cut, including the return cuff, is disjoint from its new axis. -/
theorem actual_same_shore_corner_strict_descent_of_physical_lift
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (A : Finset (Classes.Primitive l.group)) (z : ℍ)
    (a b : ActualSimpleOriginalCurve R.val) (ha : curveTrace a.val ≠ curveTrace b.val)
    (a₀ : Classes.Primitive l.group) (ha₀ : a₀ ∈ A)
    (hOld : a₀ = Classes.classOf l.group (axisToNative R.val l a.val))
    (s ell u v : ℝ) (huv : u ≠ v) (hSpan : |v - u| < a.val.period)
    (hStart : b.val.axis s ∈
      OrbitSurface.projection l.group ⁻¹' Classes.trace l.group a₀)
    (q d : l.group) (F₀ : C(I, ℍ)) (hEnd : F₀ 1 = (d : SL(2, ℝ)) • F₀ 0)
    (hSimple : (projectedLoop l.group F₀ d hEnd).Simple)
    (hHyp : 2 < |Matrix.trace (d : SL(2, ℝ)).val|)
    (hActive : range (hyperbolicAxis d hHyp) ⊆ cutComponent l.group A z)
    (hFirst : ∀ t : I, t.val ≤ 1/2 → F₀ t = b.val.axis (s+2*t.val*ell))
    (hSecond : ∀ t : I, 1/2 ≤ t.val →
      F₀ t = (q : SL(2, ℝ)) • a.val.axis (u+(2*t.val-1)*(v-u))) :
    ∃ c : ActualSimpleOriginalCurve R.val,
      c.val.deck = l.equivalence d ∧
      actualCurveTraceIntersectionCount c a = 0 ∧
      actualCurveTraceIntersectionCount c b < actualCurveTraceIntersectionCount a b ∧
      ∀ w ∈ A, Disjoint
        (OrbitSurface.projection l.group '' range c.val.axis) (Classes.trace l.group w) := by
  let π := OrbitSurface.projection l.group
  let f := projectedLoop l.group F₀ d hEnd
  obtain ⟨c,G,hDeck,hG,hGRead⟩ := actual_simple_primitive_axis_with_original_loop_period l
    f hSimple F₀ (fun _ => rfl) d hEnd hHyp
  let wc := axisToNative R.val l c.val
  have hD : wc.deck = deckEquiv l.group d := by
    change deckEquiv l.group (l.equivalence.symm c.val.deck) = _
    rw [hDeck,MulEquiv.symm_apply_apply]
  have hRange : range c.val.axis = range (hyperbolicAxis d hHyp) :=
    representedAxis_range_eq l.group wc d hHyp hD
  have hDisj (w : Classes.Primitive l.group) (hw : w ∈ A) :
      Disjoint (π '' range c.val.axis) (Classes.trace l.group w) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ h
    exact cutComponent_subset l.group A z (hActive (hRange ▸ hx)) ⟨w,hw,h⟩
  have hOldTrace : Classes.trace l.group a₀ = π '' range a.val.axis := by
    rw [hOld,Classes.trace_classOf]
    rfl
  let e := WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l
  have hAlmost : Disjoint (curveTrace c.val) (curveTrace a.val) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hEq⟩
    have hEq' : π y = π x := e.injective hEq
    apply Set.disjoint_left.mp (hDisj a₀ ha₀) ⟨x,hx,rfl⟩
    rw [hOldTrace]
    exact ⟨y,hy,hEq'⟩
  have hZero : actualCurveTraceIntersectionCount c a = 0 := by
    have hNon : (curveTrace c.val).Nonempty := ⟨π₀ (c.val.axis 0),⟨_,mem_range_self _,rfl⟩⟩
    have hNe : curveTrace c.val ≠ curveTrace a.val := by
      intro h
      obtain ⟨x,hx⟩ := hNon
      exact Set.disjoint_left.mp hAlmost hx (h ▸ hx)
    simp [actualCurveTraceIntersectionCount,hNe,hAlmost.inter_eq]
  have hTarget : curveTrace c.val ≠ curveTrace b.val := by
    intro he
    have hx : π₀ (b.val.axis s) ∈ curveTrace b.val := ⟨_,mem_range_self _,rfl⟩
    have hTrace : π₀ (b.val.axis s) ∈ curveTrace a.val := by
      change π (b.val.axis s) ∈ Classes.trace l.group a₀ at hStart
      rw [hOldTrace] at hStart
      obtain ⟨x,hx,hEq⟩ := hStart
      exact ⟨x,hx,congrArg e hEq⟩
    exact Set.disjoint_left.mp hAlmost (he.symm ▸ hx) hTrace
  have hGFirst (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1/2)) :
      G r = b.val.axis (s+2*r*((s+ell)-s)) := by
    let t : I := ⟨r, ⟨hr.1,by linarith [hr.2]⟩⟩
    rw [show s+ell-s = ell by ring]
    exact (hGRead t).trans (hFirst t hr.2)
  have hGSecond (r : ℝ) (hr : r ∈ Icc (1/2 : ℝ) 1) :
      G r = (l.equivalence q : PSL2) • a.val.axis (u+(2*r-1)*(v-u)) := by
    let t : I := ⟨r,⟨by linarith [hr.1],hr.2⟩⟩
    exact (hGRead t).trans ((hSecond t hr.1).trans (lift_action _ l _ _).symm)
  have hStart₀ : F₀ 0 = b.val.axis s := by
    have hh := hFirst (0 : I) (by norm_num)
    change F₀ 0 = b.val.axis (s+2*(0 : ℝ)*ell) at hh
    simpa only [zero_mul,mul_zero,add_zero] using hh
  have hEnd₁ : F₀ 1 = (q : SL(2, ℝ)) • a.val.axis v := by
    have hh := hSecond (1 : I) (by norm_num)
    convert hh using 3
    norm_num
  have hu : π₀ (a.val.axis u) ∈ curveTrace b.val := by
    let m : I := ⟨1/2,by norm_num⟩
    have hF : F₀ m = b.val.axis (s+ell) := by
      have hh := hFirst m le_rfl
      convert hh using 2
      norm_num [m]
    have hQ : F₀ m = (q : SL(2, ℝ)) • a.val.axis u := by
      have hh := hSecond m le_rfl
      convert hh using 3
      norm_num [m]
    have he : π (a.val.axis u) = π (b.val.axis (s+ell)) :=
      (OrbitSurface.projection_smul l.group q _).symm.trans
        (congrArg π (hQ.symm.trans hF))
    exact ⟨_,mem_range_self _,(congrArg e he).symm⟩
  have hv : π₀ (a.val.axis v) ∈ curveTrace b.val := by
    have hQ : π (a.val.axis v) = π (F₀ 1) :=
      ((congrArg π hEnd₁).trans (OrbitSurface.projection_smul l.group q _)).symm
    have hR : π (F₀ 1) = π (b.val.axis s) :=
      (congrArg π hEnd).trans ((OrbitSurface.projection_smul l.group d _).trans
        (congrArg π hStart₀))
    exact ⟨_,mem_range_self _,(congrArg e (hQ.trans hR)).symm⟩
  obtain ⟨K,hCount,hBudget⟩ := actual_either_surgery_cuff_arc_budget l a b ha u v huv hSpan hu hv
  have hGSimple : InjOn (π₀ ∘ G) (Ico 0 1) := by
    intro x hx y hy he
    let x' : I := ⟨x,⟨hx.1,hx.2.le⟩⟩
    let y' : I := ⟨y,⟨hy.1,hy.2.le⟩⟩
    have hSame : f.map x' = f.map y' := by
      apply e.injective
      change π₀ (F₀ x') = π₀ (F₀ y')
      rw [← hGRead x',← hGRead y']
      exact he
    exact congrArg Subtype.val (hSimple ⟨hx.1,hx.2⟩ ⟨hy.1,hy.2⟩ hSame)
  have hBound := actual_corner_axis_intersections_le_shorter_arc_hits a b c hTarget G hG
    hGSimple (l.equivalence q) s (s+ell) u v huv K hGFirst hGSecond hCount
  exact ⟨c,hDeck,hZero,by omega,hDisj⟩

end WP.V5.BoundaryRelabelProposal
