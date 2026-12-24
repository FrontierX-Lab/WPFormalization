import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Step
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.SpinePath
import Mathlib.Data.List.Induction

/-! Borel measurability of the literal finite list fold in Geometry.trace.
Invalid paths remain none; no new countable tree decoder is introduced. -/
noncomputable section
namespace WP.V5.Brownian.BC.CodeCoordinates
open MeasureTheory WP.V5.Brownian.BC.Geometry Common

@[fun_prop] theorem measurable_option_add :
    Measurable (fun q : ℝ × Option (TraceState × ℝ) =>
      q.2.map (fun r => (r.1,q.1+r.2))) := by
  apply measurable_prod_option
  · exact measurable_const
  · exact measurable_some.comp (measurable_snd.fst.prodMk
      (measurable_fst.add measurable_snd.snd))

@[fun_prop] theorem measurable_traceAdvance (b : Bool) :
    Measurable (fun p : Code × Option (TraceState × ℝ) => p.2.bind (fun q =>
      (nextState p.1 b q.1).map (fun r => (r.1,q.2+r.2)))) := by
  apply measurable_prod_option
  · exact measurable_const
  · exact measurable_option_add.comp (measurable_snd.snd.prodMk
      ((measurable_nextState b).comp (measurable_fst.prodMk measurable_snd.fst)))

@[fun_prop] theorem measurable_trace (p : List Bool) : Measurable (fun c : Code => trace c p) := by
  induction p using List.reverseRecOn with
  | nil => exact measurable_some.comp (measurable_initialState.prodMk measurable_const)
  | append_singleton p b ih =>
    simp_rw [FirstCut.trace_append_one]
    exact (measurable_traceAdvance b).comp (measurable_id.prodMk ih)

@[fun_prop] theorem measurable_isSome {A : Type*} [MeasurableSpace A] :
    Measurable (Option.isSome : Option A → Bool) := by
  convert measurable_option_rec false (fun _ : A => true) measurable_const using 1
  funext q
  cases q <;> rfl

theorem measurableSet_validAddress (p : List Bool) : MeasurableSet {c : Code | ValidAddress c p} :=
  measurableSet_eq_fun (measurable_isSome.comp (measurable_trace p)) measurable_const

@[fun_prop] theorem measurable_getD {A : Type*} [MeasurableSpace A] (a : A) :
    Measurable (fun q : Option A => q.getD a) := by
  convert measurable_option_rec a id measurable_id using 1
  funext q
  cases q <;> rfl

@[fun_prop] theorem measurable_trace_label (p : List Bool) :
    Measurable (fun c : Code => ((trace c p).map Prod.snd).getD 0) :=
  (measurable_getD 0).comp ((measurable_option_map measurable_snd).comp (measurable_trace p))

@[fun_prop] theorem measurable_trace_angles (p : List Bool) :
    Measurable (fun c : Code => (trace c p).bind (fun q => nodeAngles c q.1)) := by
  have hm : Measurable (fun z : Code × Option (TraceState × ℝ) =>
      z.2.bind (fun q => nodeAngles z.1 q.1)) := by
    apply measurable_prod_option
    · exact measurable_const
    · exact measurable_nodeAngles.comp (measurable_fst.prodMk measurable_snd.fst)
  exact hm.comp (measurable_id.prodMk (measurable_trace p))

end WP.V5.Brownian.BC.CodeCoordinates
