import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.TraceState

/-! Joint Borel measurability of the ORIGINAL finite-child/spine lookup,
retaining every stored side tree, both orientations and all real labels. -/
noncomputable section
namespace WP.V5.Brownian.BC.CodeCoordinates
open MeasureTheory WP.V5.Brownian.BC.Geometry Common

@[fun_prop] theorem measurable_leftIncrement :
    Measurable (fun ab : ℝ×ℝ => leftLabelIncrement ab.1 ab.2) := by
  unfold leftLabelIncrement
  fun_prop

@[fun_prop] theorem measurable_rightIncrement :
    Measurable (fun ab : ℝ×ℝ => rightLabelIncrement ab.1 ab.2) := by
  unfold rightLabelIncrement
  fun_prop

def finiteNext (b : Bool) : AngleTree → Option (TraceState × ℝ)
  | .nil => none
  | .node ab l r => if b then some (.finite r,rightLabelIncrement ab.1 ab.2)
      else some (.finite l,leftLabelIncrement ab.1 ab.2)

@[fun_prop] theorem measurable_finiteNext (b : Bool) : Measurable (finiteNext b) := by
  apply (measurable_angleTree_iff _).mpr
  intro s
  cases s with
  | nil => exact measurable_const
  | node u l r =>
    cases u
    have ha : Measurable (firstAngles l r) := WP.V5.BC.measurable_firstAngles l r
    have hl : Measurable (fun x : Coordinates (.node () l r) =>
        TraceState.finite (decode l (leftCoordinates l r x))) :=
      measurable_stateFinite.comp (measurable_decode.comp
        ((WP.V5.BC.measurable_sigma_inclusion l).comp (WP.V5.BC.measurable_leftCoordinates l r)))
    have hr : Measurable (fun x : Coordinates (.node () l r) =>
        TraceState.finite (decode r (rightCoordinates l r x))) :=
      measurable_stateFinite.comp (measurable_decode.comp
        ((WP.V5.BC.measurable_sigma_inclusion r).comp (WP.V5.BC.measurable_rightCoordinates l r)))
    cases b
    · exact measurable_some.comp (hl.prodMk (measurable_leftIncrement.comp ha))
    · exact measurable_some.comp (hr.prodMk (measurable_rightIncrement.comp ha))

@[fun_prop] theorem measurable_spineAngles : Measurable spineAngles := by
  have hm : MeasurableSet {s : SpineStep | s.1 = true} :=
    measurableSet_eq_fun measurable_fst measurable_const
  exact Measurable.ite hm
    (measurable_snd.fst.snd.prodMk measurable_snd.fst.fst)
    (measurable_snd.fst.fst.prodMk measurable_snd.fst.snd)

@[fun_prop] theorem measurable_initialState : Measurable initialState :=
  (measurable_stateFinite.comp measurable_decode).sumElim measurable_const

@[fun_prop] theorem measurable_nextState (b : Bool) :
    Measurable (fun q : Code × TraceState => nextState q.1 b q.2) := by
  apply measurable_prod_traceState
  · have he : (fun q : Code × AngleTree => nextState q.1 b (.finite q.2)) =
        (fun q => finiteNext b q.2) := by
      funext q
      cases q.2 <;> rfl
    rw [he]
    exact (measurable_finiteNext b).comp measurable_snd
  · apply measurable_from_prod_countable_left
    intro k
    apply measurable_fun_sum
    · exact measurable_const
    · change Measurable (fun w : Spine 0 => nextState (.inr w) b (.spine k))
      have hs : Measurable (fun w : Spine 0 => w.val k) :=
        (measurable_pi_apply k).comp measurable_subtype_coe
      have ha := measurable_spineAngles.comp hs
      have hi : Measurable (fun w : Spine 0 => if b then
          rightLabelIncrement (spineAngles (w.val k)).1 (spineAngles (w.val k)).2
          else leftLabelIncrement (spineAngles (w.val k)).1 (spineAngles (w.val k)).2) := by
        cases b
        · exact measurable_leftIncrement.comp ha
        · exact measurable_rightIncrement.comp ha
      have hside : Measurable (fun w : Spine 0 =>
          TraceState.finite (decode (sideTree (w.val k)).1 (sideTree (w.val k)).2)) :=
        measurable_stateFinite.comp (measurable_decode.comp (measurable_snd.snd.comp hs))
      have hm : MeasurableSet {w : Spine 0 | b == !(w.val k).1} := by
        exact measurableSet_eq_fun
          ((measurable_of_countable (fun a : Bool => b == !a)).comp hs.fst) measurable_const
      exact Measurable.ite hm
        (measurable_some.comp ((show Measurable (fun _ : Spine 0 => TraceState.spine (k+1)) from measurable_const).prodMk hi))
        (measurable_some.comp (hside.prodMk hi))

@[fun_prop] theorem measurable_nodeAngles :
    Measurable (fun q : Code × TraceState => nodeAngles q.1 q.2) := by
  apply measurable_prod_traceState
  · have he : (fun q : Code × AngleTree => nodeAngles q.1 (.finite q.2)) =
        (fun q => match q.2 with | .nil => none | .node ab _ _ => some ab) := by
      funext q
      cases q.2 <;> rfl
    rw [he]
    exact measurable_treeAngles.comp measurable_snd
  · apply measurable_from_prod_countable_left
    intro k
    apply measurable_fun_sum
    · exact measurable_const
    · exact measurable_some.comp (measurable_spineAngles.comp
        ((measurable_pi_apply k).comp measurable_subtype_coe))

end WP.V5.Brownian.BC.CodeCoordinates
