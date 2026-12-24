import Papers.WP.Proof.RandomGeometry.V5BCNative.PackedTrace.Objects

/-! Borel measurability of literal packed coordinates and original trace
transitions. No topology is placed arbitrarily on all angle-labelled trees. -/
noncomputable section
namespace WP.V5.Brownian.BC.PackedTrace
open Common MeasureTheory
open WP.V5.Brownian.BC.Geometry

theorem measurable_finiteNext (b : Bool) : Measurable (finiteNext b) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  cases s with
  | nil => exact measurable_const
  | node u l r =>
    cases u
    have hleft : Measurable (leftCoordinates l r) :=
      measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
    have hright : Measurable (rightCoordinates l r) :=
      measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
    have hfirst : Measurable (firstAngles l r) := measurable_pi_apply _
    have hL : Measurable (fun x => leftLabelIncrement (firstAngles l r x).1 (firstAngles l r x).2) := by
      unfold leftLabelIncrement
      fun_prop
    have hR : Measurable (fun x => rightLabelIncrement (firstAngles l r x).1 (firstAngles l r x).2) := by
      unfold rightLabelIncrement
      fun_prop
    cases b
    · exact measurable_inr.comp ((measurable_inl.comp
        ((WP.V5.BC.measurable_sigma_inclusion l).comp hleft)).prodMk hL)
    · exact measurable_inr.comp ((measurable_inl.comp
        ((WP.V5.BC.measurable_sigma_inclusion r).comp hright)).prodMk hR)

theorem measurable_spineAngles : Measurable spineAngles := by
  unfold spineAngles
  apply Measurable.ite (measurable_fst (measurableSet_singleton true))
  · exact measurable_snd.fst.snd.prodMk measurable_snd.fst.fst
  · exact measurable_snd.fst.fst.prodMk measurable_snd.fst.snd

theorem measurable_sourceNext (b : Bool) : Measurable (sourceNext b) := by
  apply measurable_from_prod_countable_left
  intro k
  have hs : Measurable (fun w : Spine 0 => w.val k) :=
    (measurable_pi_apply k).comp measurable_subtype_coe
  have ha := measurable_spineAngles.comp hs
  have hL : Measurable (fun w : Spine 0 => leftLabelIncrement (spineAngles (w.val k)).1
      (spineAngles (w.val k)).2) := by unfold leftLabelIncrement;fun_prop
  have hR : Measurable (fun w : Spine 0 => rightLabelIncrement (spineAngles (w.val k)).1
      (spineAngles (w.val k)).2) := by unfold rightLabelIncrement;fun_prop
  have hb : Measurable (fun w : Spine 0 => b == !(w.val k).1) :=
    (measurable_of_countable (fun z : Bool => b == !z)).comp hs.fst
  have hp := hb (measurableSet_singleton true)
  cases b
  · change Measurable (fun w : Spine 0 => if false == !(w.val k).1 then
      Sum.inr (Sum.inr (k+1),leftLabelIncrement (spineAngles (w.val k)).1 (spineAngles (w.val k)).2)
      else Sum.inr (Sum.inl (sideTree (w.val k)),leftLabelIncrement (spineAngles (w.val k)).1 (spineAngles (w.val k)).2))
    exact Measurable.ite hp (measurable_inr.comp (measurable_const.prodMk hL))
      (measurable_inr.comp ((measurable_inl.comp hs.snd.snd).prodMk hL))
  · change Measurable (fun w : Spine 0 => if true == !(w.val k).1 then
      Sum.inr (Sum.inr (k+1),rightLabelIncrement (spineAngles (w.val k)).1 (spineAngles (w.val k)).2)
      else Sum.inr (Sum.inl (sideTree (w.val k)),rightLabelIncrement (spineAngles (w.val k)).1 (spineAngles (w.val k)).2))
    exact Measurable.ite hp (measurable_inr.comp (measurable_const.prodMk hR))
      (measurable_inr.comp ((measurable_inl.comp hs.snd.snd).prodMk hR))

theorem measurable_next (b : Bool) : Measurable (fun q : Code × State => next q.1 b q.2) := by
  have hsp : Measurable (fun q : Code × ℕ =>
      q.1.elim (fun _ => Sum.inl ()) (fun w => sourceNext b (w,q.2))) := by
    have he := ((measurable_const : Measurable (fun _ : FiniteTree × ℕ => (Sum.inl () : Outcome))).sumElim
      (measurable_sourceNext b)).comp
      (MeasurableEquiv.sumProdDistrib FiniteTree (Spine 0) ℕ).measurable
    convert he using 1
    funext q
    rcases q with ⟨c,k⟩
    cases c <;> rfl
  have he := (((measurable_finiteNext b).comp (measurable_snd : Measurable (Prod.snd : Code × FiniteTree → FiniteTree))).sumElim hsp).comp
    (MeasurableEquiv.prodSumDistrib Code FiniteTree ℕ).measurable
  convert he using 1
  funext q
  rcases q with ⟨c,st⟩
  cases st <;> rfl

theorem measurable_initial : Measurable initial :=
  measurable_inl.sumElim measurable_const

lemma measurable_addLabel : Measurable (fun q : ℝ × Outcome =>
    q.2.elim (fun _ => Sum.inl ()) (fun r => Sum.inr (r.1,q.1+r.2))) := by
  have hh : Measurable (fun q : ℝ × (State × ℝ) => Sum.inr (q.2.1,q.1+q.2.2) :
      ℝ × (State × ℝ) → Outcome) :=
    measurable_inr.comp (measurable_snd.fst.prodMk (measurable_fst.add measurable_snd.snd))
  have he := ((measurable_const : Measurable (fun _ : ℝ × Unit => (Sum.inl () : Outcome))).sumElim hh).comp
    (MeasurableEquiv.prodSumDistrib ℝ Unit (State × ℝ)).measurable
  convert he using 1
  funext q
  rcases q with ⟨L,st⟩
  cases st <;> rfl

theorem measurable_advance (b : Bool) : Measurable (fun q : Code × Outcome => advance q.1 b q.2) := by
  have hh : Measurable (fun q : Code × (State × ℝ) => advance q.1 b (Sum.inr q.2)) :=
    measurable_addLabel.comp (measurable_snd.snd.prodMk
      ((measurable_next b).comp (measurable_fst.prodMk measurable_snd.fst)))
  have he := ((measurable_const : Measurable (fun _ : Code × Unit => (Sum.inl () : Outcome))).sumElim hh).comp
    (MeasurableEquiv.prodSumDistrib Code Unit (State × ℝ)).measurable
  convert he using 1
  funext q
  rcases q with ⟨c,st⟩
  cases st <;> rfl

theorem measurable_run (path : List Bool) : Measurable (fun c : Code => run c path) := by
  have hh : ∀ p : List Bool,Measurable (fun q : Code × Outcome =>
      p.foldl (fun state b => advance q.1 b state) q.2) := by
    intro p
    induction p with
    | nil => exact measurable_snd
    | cons b p ih => exact ih.comp (measurable_fst.prodMk (measurable_advance b))
  exact (hh path).comp (measurable_id.prodMk (measurable_inr.comp (measurable_initial.prodMk measurable_const)))

end WP.V5.Brownian.BC.PackedTrace
