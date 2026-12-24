import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.MarkedBlackRootBorel

/-! Preserve each complete actual finite black side tree of the stopped
ordinary root. The surviving infinite child is excluded by its true address. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open MeasureTheory Set
namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP.V5.Brownian.BC.Geometry Common ComponentPruning CodeCoordinates
open TerminalPort FirstRecordExact FixedCutProduct

private theorem measurable_incomingNonobtuse : Measurable incomingNonobtuse := by
  apply (measurable_angleTree_iff _).mpr
  intro s
  cases s with
  | nil => exact measurable_const
  | node u l r =>
    cases u
    apply MeasurableSet.mem
    exact measurableSet_le measurable_const
      ((WP.V5.BC.measurable_firstAngles l r).fst.add (WP.V5.BC.measurable_firstAngles l r).snd)

private def branchPayloadAt (a : ℝ) (t : AngleTree) (path : List Bool) : Option AngleTree := by
  classical
  exact if cutAt a t then blackPayloadAt (.blackLeaf t) path else blackPayloadAt (crop t) path

private theorem measurable_branchPayloadAt (path : List Bool)
    (hCrop : Measurable (fun t : AngleTree => blackPayloadAt (crop t) path)) :
    Measurable (fun p : ℝ × AngleTree => branchPayloadAt p.1 p.2 path) := by
  have hCut : MeasurableSet {p : ℝ × AngleTree | cutAt p.1 p.2} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurable_incomingNonobtuse.comp measurable_snd).setOf
  have hBlack : Measurable (fun p : ℝ × AngleTree => blackPayloadAt (.blackLeaf p.2) path) := by
    cases path with
    | nil => exact measurable_some.comp measurable_snd
    | cons b tail => exact measurable_const
  exact Measurable.ite hCut hBlack (hCrop.comp measurable_snd)

private theorem measurable_croppedPayloadAt (path : List Bool) :
    Measurable (fun t : AngleTree => blackPayloadAt (crop t) path) := by
  classical
  induction path with
  | nil =>
    have h : (fun t : AngleTree => blackPayloadAt (crop t) []) = fun _ => none := by
      funext t
      cases t <;> rfl
    rw [h]
    exact measurable_const
  | cons b tail ih =>
    apply (measurable_angleTree_iff _).mpr
    intro s
    cases s with
    | nil => exact measurable_const
    | node u l r =>
      cases u
      let ab := firstAngles l r
      let L (x : Coordinates (.node () l r)) := decode l (leftCoordinates l r x)
      let R (x : Coordinates (.node () l r)) := decode r (rightCoordinates l r x)
      have hab : Measurable ab := WP.V5.BC.measurable_firstAngles l r
      cases b
      · have hL : Measurable L := measurable_decode.comp
          ((WP.V5.BC.measurable_sigma_inclusion l).comp (WP.V5.BC.measurable_leftCoordinates l r))
        have he (x : Coordinates (.node () l r)) :
            blackPayloadAt (crop (decode (.node () l r) x)) (false :: tail) =
              branchPayloadAt (ab x).1 (L x) tail := by
          change blackPayloadAt (if cutAt (ab x).1 (L x) then .blackLeaf (L x) else crop (L x)) tail = _
          unfold branchPayloadAt
          split_ifs <;> rfl
        simp only [he]
        exact (measurable_branchPayloadAt tail ih).comp (hab.fst.prodMk hL)
      · have hR : Measurable R := measurable_decode.comp
          ((WP.V5.BC.measurable_sigma_inclusion r).comp (WP.V5.BC.measurable_rightCoordinates l r))
        have he (x : Coordinates (.node () l r)) :
            blackPayloadAt (crop (decode (.node () l r) x)) (true :: tail) =
              branchPayloadAt (ab x).2 (R x) tail := by
          change blackPayloadAt (if cutAt (ab x).2 (R x) then .blackLeaf (R x) else crop (R x)) tail = _
          unfold branchPayloadAt
          split_ifs <;> rfl
        simp only [he]
        exact (measurable_branchPayloadAt tail ih).comp (hab.snd.prodMk hR)

private theorem measurable_siblingPayloadAt (path : List Bool) :
    Measurable (fun s : SpineStep => blackPayloadAt (siblingCrop s) path) := by
  classical
  have h := (measurable_branchPayloadAt path (measurable_croppedPayloadAt path)).comp
    (measurable_snd.fst.fst.prodMk (measurable_decode.comp measurable_snd.snd) :
      Measurable (fun s : SpineStep => (finiteType s,decode (sideTree s).1 (sideTree s).2)))
  have he (s : SpineStep) : blackPayloadAt (siblingCrop s) path =
      branchPayloadAt (finiteType s) (decode (sideTree s).1 (sideTree s).2) path := by
    unfold siblingCrop branchPayloadAt
    dsimp only
    split_ifs <;> rfl
  simp only [he]
  exact h

private theorem measurable_extendFramePayloadAt {A : Type*} [MeasurableSpace A]
    {step : A → SpineStep} {frame : A → BlackContext} (hs : Measurable step)
    (hf : ∀ path, Measurable (fun p => blackPayloadAt ((frame p).fill .nil) path))
    (path : List Bool) :
    Measurable (fun p => blackPayloadAt ((extendFrame (step p) (frame p)).fill .nil) path) := by
  cases path with
  | nil =>
    have he (p : A) : blackPayloadAt ((extendFrame (step p) (frame p)).fill .nil) [] = none := by
      unfold extendFrame
      split_ifs <;> rfl
    simpa only [he] using (measurable_const (a := (none : Option AngleTree)) :
      Measurable (fun _ : A => none))
  | cons b tail =>
    let rest (p : A) := blackPayloadAt ((frame p).fill .nil) tail
    let sibling (p : A) := blackPayloadAt (siblingCrop (step p)) tail
    have hr : Measurable rest := hf tail
    have hc : Measurable sibling := (measurable_siblingPayloadAt tail).comp hs
    have hm : MeasurableSet {p : A | (step p).1 = true} :=
      measurableSet_eq_fun hs.fst measurable_const
    cases b
    · have he (p : A) :
          blackPayloadAt ((extendFrame (step p) (frame p)).fill .nil) (false :: tail) =
            if (step p).1 then rest p else sibling p := by
        unfold extendFrame
        split_ifs <;> rfl
      simpa only [he] using (Measurable.ite hm hr hc)
    · have he (p : A) :
          blackPayloadAt ((extendFrame (step p) (frame p)).fill .nil) (true :: tail) =
            if (step p).1 then sibling p else rest p := by
        unfold extendFrame
        split_ifs <;> rfl
      simpa only [he] using (Measurable.ite hm hc hr)

private theorem measurable_parentFramePayloadAt (h : ℕ) (path : List Bool) :
    Measurable (fun p : PrefixData (h+1) => blackPayloadAt ((parentFrame h p).fill .nil) path) := by
  induction h generalizing path with
  | zero =>
    simp only [parentFrame_zero]
    exact measurable_extendFramePayloadAt (frame := fun _ => .hole)
      (measurable_pi_apply (0 : Fin 1)) (fun _ => measurable_const) path
  | succ h ih =>
    simp only [parentFrame_succ]
    have hShift : Measurable (fun p : PrefixData (h+2) => fun j : Fin (h+1) => p j.succ) :=
      Measurable.of_eval (fun _ => measurable_pi_apply _)
    exact measurable_extendFramePayloadAt
      (frame := fun p : PrefixData (h+2) => parentFrame h (fun j => p j.succ))
      (measurable_pi_apply (0 : Fin (h+2))) (fun a => (ih a).comp hShift) path

/-- The finite side tree at a real black descendant address. The survivor
address is excluded, and non-black addresses have no payload. -/
def blackSiblingAtFirstCut (q : CutRecord) (path : List Bool) : Option AngleTree :=
  let b := parentFrame q.1 q.2
  if path = b.address then none else blackPayloadAt (b.fill .nil) path

theorem measurable_blackSiblingAtFirstCut (path : List Bool) :
    Measurable (fun q => blackSiblingAtFirstCut q path) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro h
  have hAddr : Measurable (fun p : PrefixData (h+1) => path = (parentFrame h p).address) := by
    simp_rw [parentFrame_address]
    have hBits : Measurable (fun p : PrefixData (h+1) => fun j : Fin (h+1) => (p j).1) :=
      Measurable.of_eval (fun _ => (measurable_pi_apply _).fst)
    exact (measurable_of_countable (f := fun a : Fin (h+1) → Bool =>
      path = List.ofFn (fun j => !(a j)))).comp hBits
  exact Measurable.ite hAddr.setOf measurable_const (measurable_parentFramePayloadAt h path)

theorem blackSiblingAtFirstCut_actual (q : CutRecord) (path : List Bool)
    (h : path ≠ (parentFrame q.1 q.2).address) (child : AngleTree) :
    blackSiblingAtFirstCut q path =
      blackPayloadAt ((parentFrame q.1 q.2).fill child) path := by
  rw [blackSiblingAtFirstCut, ite_eq_right h]
  exact blackPayloadAt_fill_other _ _ _ _ h

open RootCone SourceTail

/-- Exact product for the genuine whole continuing child and the original
marked angular root together with every other complete finite black tree. -/
theorem black_first_cut_full_root_and_successor (S : SourceFamily) (T : ClassicalSpineSource halfType) :
    let root : CutRecord → BlackMutantRootSeed × (List Bool → Option AngleTree) :=
      fun q => (blackMutantAtFirstCut q,blackSiblingAtFirstCut q)
    (recordedCutLaw halfType T).map (Prod.map root id) =
      ((cutRecordMeasure halfType).map root).prod (sourceTrajectoryLaw halfType (S halfType)) := by
  intro root
  have hr : Measurable root := measurable_blackMutantAtFirstCut.prodMk
    (Measurable.of_eval measurable_blackSiblingAtFirstCut)
  let _ := cutRecordMeasure_probability S halfType T
  let _ : IsProbabilityMeasure (sourceTrajectoryLaw halfType (S halfType)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr (S halfType).isProbability
  rw [recordedCutLaw_product S, ← Measure.map_prod_map _ _ hr measurable_id, Measure.map_id]

end WP.V5.Brownian.BC.OrdinaryOffspring
