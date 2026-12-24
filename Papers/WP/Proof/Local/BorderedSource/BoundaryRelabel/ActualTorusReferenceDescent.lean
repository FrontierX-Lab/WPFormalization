import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSeparatingReferenceDescent
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOppositeShoreSurgery
import Papers.WP.Proof.Geometry.ActualOrderedLoopPantsShoreArea

/-! The actual once-ended torus cuff reaches its target by genuine
single-crossing S moves, retaining the original spectator axes. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.MarkedReference
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Topology

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Δ" => l.group
local notation "m" => pantsDimension g n
local notation "π₀" => projection R.val
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
local notation "e" => WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l

private theorem original_surgery_intersection_count_congr
    (a b d : ActualSimpleOriginalCurve R.val) (h : curveTrace a.val = curveTrace d.val) :
    actualCurveTraceIntersectionCount a b = actualCurveTraceIntersectionCount b d := by
  classical
  by_cases he : curveTrace a.val = curveTrace b.val
  · simp [actualCurveTraceIntersectionCount,he,h.symm]
  · simp only [actualCurveTraceIntersectionCount,h.symm,he,Ne.symm he,ite_false]
    rw [inter_comm]

set_option maxHeartbeats 1550000 in
-- The original signed shore cycle and the exact closing cuff surgery are both measured on this chart.
/-- A loop cuff with at least two target intersections has a genuine S
replacement that reduces that count and keeps the other original axes. -/
theorem actual_loop_reference_cuff_decreases_target
    (D : ReferencePants R P g) (i : Fin m) (hLoop : ¬ OriginalNativeCuffNonloop l D i)
    (b : ActualSimpleOriginalCurve R.val)
    (hb : ∀ j, j ≠ i → Disjoint (curveTrace b.val) (curveTrace (D.axis j)))
    (hTwo : 2 ≤ actualCurveTraceIntersectionCount b (originalReferenceCuffCurve D i)) :
    ∃ E : ReferencePants R P g, OriginalGeometricPantsMove l D E ∧
      ¬ OriginalNativeCuffNonloop l E i ∧
      actualCurveTraceIntersectionCount b (originalReferenceCuffCurve E i) <
        actualCurveTraceIntersectionCount b (originalReferenceCuffCurve D i) ∧
      ∀ j, j ≠ i → E.axis j = D.axis j := by
  classical
  let C := actualReferencePantsCut R l P D
  let F := orderedCut Δ C.classes
  let hs := orderedCut_simple Δ C.classes C.simple
  let hd := orderedCut_disjoint Δ C.classes C.disjoint
  let c := C.classes i
  let β := peripheralCuspClassEquiv R.val l P
  let hf := actual_reference_native_finite_area R l
  let T := cutData Δ C.classes C.injective C.simple C.disjoint hf β
  let α := GlobalFactory.componentIndex Δ F hf hs hd
  let w := α.symm (T.edgeVertex (i, 0))
  let z := GlobalFactory.lift Δ F w
  let hz := GlobalFactory.lift_mem Δ F w
  have hc : c ∈ F := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hLoopEq : T.edgeVertex (i, 0) = T.edgeVertex (i, 1) := Classical.not_not.mp hLoop
  have hFine := actual_pants_cut_boundaryCount_eq_three Δ C.classes C.injective C.simple
    C.disjoint hf β D.stable rfl C.component_count C.component_topology
  have hPants := hFine (T.edgeVertex (i, 0))
  have hRoom := actual_ordered_loop_pants_shore_and_area Δ C.classes C.injective C.simple
    C.disjoint hf β i hLoopEq ⟨hPants.2,hPants.1⟩
  have hSides : ∀ b : Bool,
      ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, b)).1 = factoryVertex Δ F z hz := hRoom.1
  let B := axisToNative R.val l b.val
  have hBSimple : InjOn (π ∘ B.axis) (Ico 0 B.period) := fun _ hx _ hy h =>
    b.property hx hy (congrArg e h)
  let a := originalSimpleCurveOfNativeCuff l c (hs c hc)
  let old := originalReferenceCuffCurve D i
  have hA : curveTrace a.val = e '' Classes.trace Δ c :=
    originalSimpleCurveOfNativeCuff_trace l c (hs c hc)
  have hOld : curveTrace a.val = curveTrace old.val :=
    hA.trans (actual_native_reference_trace l D i)
  have hCount (x : ActualSimpleOriginalCurve R.val) :
      actualCurveTraceIntersectionCount x a = actualCurveTraceIntersectionCount x old := by
    simp only [actualCurveTraceIntersectionCount,hOld]
  have hTwo' : 2 ≤ actualCurveTraceIntersectionCount b a := (hCount b).symm ▸ hTwo
  have hNe : curveTrace b.val ≠ curveTrace a.val := by
    intro he
    simp [actualCurveTraceIntersectionCount,he] at hTwo'
  have hBDiff : Classes.classOf Δ B ≠ c := by
    intro he
    apply hNe
    rw [hA,← he,Classes.trace_classOf,image_image]
    rfl
  obtain ⟨Q,hQ,hCard⟩ := exists_actual_geodesic_intersection_times l b a hNe 0
  obtain ⟨s,hs₀,t,ht₀,hst⟩ := Finset.one_lt_card.mp (hCard.symm ▸ hTwo')
  have hPhase (q : ℝ) (hq : q ∈ Q) : q ∈ (π ∘ B.axis) ⁻¹' Classes.trace Δ c ∩ Ico 0 B.period := by
    have h := (hQ q).mp hq
    have hBound : q ∈ Ico 0 b.val.period := by simpa only [zero_add] using h.1
    refine ⟨?_,hBound⟩
    change π (B.axis q) ∈ Classes.trace Δ c
    rw [hA] at h
    exact (e).injective.mem_set_image.mp h.2
  have hTwoNative : ¬ ((π ∘ B.axis) ⁻¹' Classes.trace Δ c ∩ Ico 0 B.period).Subsingleton :=
    fun h => hst (h (hPhase s hs₀) (hPhase t ht₀))
  have hAvoid := actual_native_target_avoids_retained_reference l D i b hb
  obtain ⟨q,p,g',hq,hRange,hGaps⟩ := actual_single_pants_cyclic_arcs_join_opposite_shores Δ
    F hs hd z hz c hc hSides hRoom.2.1 hRoom.2.2 B hBDiff hBSimple hAvoid hTwoNative
  let r : Fin (q + 1) := 0
  let v := periodicSuccessorTime B.period p r
  let d := (deckEquiv Δ).symm B.deck
  let j := finRotate (q + 1) r
  let gm := if r = Fin.last q then d * g' j else g' j
  obtain ⟨hLt,hShort,hAway,hg,hz',hOpp⟩ := hGaps r
  have hp (t : Fin (q + 1)) : p t ∈ Ico 0 B.period :=
    ((hRange ▸ mem_range_self t) : p t ∈ (π ∘ B.axis) ⁻¹' Classes.trace Δ c ∩ Ico 0 B.period).2
  have hr : r ≠ Fin.last q := fun h => hq.ne' ((congrArg Fin.val h).symm)
  have hv : v ∈ Ico 0 B.period := by
    simpa only [v,periodicSuccessorTime,hr,ite_false,add_zero,j] using hp j
  have hApart : Disjoint ((π₀ ∘ b.val.axis) '' Ioo (p r) v) (curveTrace a.val) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t,ht,rfl⟩ hh
    rw [hA] at hh
    exact hAway t ht ((e).injective.mem_set_image.mp hh)
  have hInjT : InjOn (π₀ ∘ b.val.axis) (Icc (p r) v) := by
    apply b.property.mono
    intro t ht
    exact ⟨(hp r).1.trans ht.1,ht.2.trans_lt hv.2⟩
  obtain ⟨x,hOne,hLess,hRetain⟩ := actual_opposite_shore_surgery_descends l F hs hd c hc b
    hAvoid (p r) v hLt hShort (g' r) gm hg hz' hOpp hApart hInjT
  have hx (j : Fin m) (hj : j ≠ i) : Disjoint (curveTrace x.val) (curveTrace (D.axis j)) :=
    actual_native_reference_trace l D j ▸ hRetain (C.classes j)
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) (fun he => hj (C.injective he))
  obtain ⟨E,hStep,hLoop',hAxis,hKeep⟩ :=
    exists_actual_one_hit_reference_torus_move l D i hLoop x hx ((hCount x) ▸ hOne)
  have hNew : curveTrace x.val = curveTrace (originalReferenceCuffCurve E i).val :=
    (congrArg curveTrace hAxis).symm
  have hOldCount := original_surgery_intersection_count_congr a b old hOld
  have hNewCount := original_surgery_intersection_count_congr x b (originalReferenceCuffCurve E i)
    hNew
  exact ⟨E,hStep,hLoop',hNewCount ▸ hOldCount ▸ hLess,hKeep⟩

/-- Every genuine target in the original once-ended torus chamber is
reached by a path of exact original S moves with fixed spectators. -/
theorem actual_torus_reference_pants_paths_to_target
    (D : ReferencePants R P g) (i : Fin m) (hLoop : ¬ OriginalNativeCuffNonloop l D i)
    (b : ActualSimpleOriginalCurve R.val)
    (hb : ∀ j, j ≠ i → Disjoint (curveTrace b.val) (curveTrace (D.axis j))) :
    ∃ E : ReferencePants R P g,
      Relation.ReflTransGen (OriginalGeometricPantsMove l) D E ∧
      curveTrace (E.axis i) = curveTrace b.val ∧
      ∀ j, j ≠ i → E.axis j = D.axis j := by
  let count (D : ReferencePants R P g) :=
    actualCurveTraceIntersectionCount b (originalReferenceCuffCurve D i)
  have aux (k : ℕ) :
      ∀ (D₀ : ReferencePants R P g), count D₀ = k → ¬ OriginalNativeCuffNonloop l D₀ i →
        (∀ j, j ≠ i → Disjoint (curveTrace b.val) (curveTrace (D₀.axis j))) →
        ∃ E : ReferencePants R P g,
          Relation.ReflTransGen (OriginalGeometricPantsMove l) D₀ E ∧
          curveTrace (E.axis i) = curveTrace b.val ∧
          ∀ j, j ≠ i → E.axis j = D₀.axis j := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro D₀ he hOldLoop hApart
      by_cases hZ : k = 0
      · exact ⟨D₀,.refl,actual_reference_target_count_zero_gives_old_trace l D₀ i b hApart
          (he.trans hZ),fun _ _ => rfl⟩
      · by_cases hOne : k = 1
        · obtain ⟨E,hStep,_,hNew,hKeep⟩ :=
            exists_actual_one_hit_reference_torus_move l D₀ i hOldLoop b hApart (he.trans hOne)
          exact ⟨E,Relation.ReflTransGen.single hStep,congrArg curveTrace hNew,hKeep⟩
        · have hTwo : 2 ≤ count D₀ := by omega
          obtain ⟨E,hStep,hLoop',hLess,hKeep⟩ :=
            actual_loop_reference_cuff_decreases_target l D₀ i hOldLoop b hApart hTwo
          have hLess' : count E < k := he ▸ hLess
          have hApart' (j : Fin m) (hj : j ≠ i) :
              Disjoint (curveTrace b.val) (curveTrace (E.axis j)) := by
            rw [hKeep j hj]
            exact hApart j hj
          obtain ⟨J,hPath,hEnd,hRetain⟩ := ih (count E) hLess' E rfl hLoop' hApart'
          exact ⟨J,(Relation.ReflTransGen.single hStep).trans hPath,hEnd,
            fun j hj => (hRetain j hj).trans (hKeep j hj)⟩
  exact aux (count D) D rfl hLoop hb

end WP.V5.BoundaryRelabelProposal
