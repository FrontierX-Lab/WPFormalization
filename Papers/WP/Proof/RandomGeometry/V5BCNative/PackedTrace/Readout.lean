import Papers.WP.Proof.RandomGeometry.V5BCNative.PackedTrace.Semantics

/-! Complete original child readout: all finite coordinates or the WHOLE
original source suffix. The label remains available in run, not discarded
or replaced by a newly sampled child. -/
noncomputable section
namespace WP.V5.Brownian.BC.PackedTrace
open Common MeasureTheory ComponentPruning
open WP.V5.Brownian.BC.Geometry

abbrev Child := Unit ⊕ (FiniteTree ⊕ Trajectory)

def childState (c : Code) : State → Child :=
  Sum.elim (fun F => Sum.inr (Sum.inl F)) (fun k =>
    c.elim (fun _ => Sum.inl ()) (fun w => Sum.inr (Sum.inr (fun n => w.val (k+n)))))

def child (c : Code) (path : List Bool) : Child :=
  (run c path).elim (fun _ => Sum.inl ()) (fun q => childState c q.1)

def originalChild (c : Code) (path : List Bool) : Child :=
  match trace c path with
  | none => Sum.inl ()
  | some (.finite t,_) => Sum.inr (Sum.inl (packAngleTree t))
  | some (.spine k,_) =>
    c.elim (fun _ => Sum.inl ()) (fun w => Sum.inr (Sum.inr (fun n => w.val (k+n))))

theorem measurable_suffix : Measurable (fun q : Spine 0 × ℕ => fun n : ℕ => q.1.val (q.2+n)) := by
  apply measurable_from_prod_countable_left
  intro k
  exact measurable_pi_iff.mpr (fun n => (measurable_pi_apply (k+n)).comp measurable_subtype_coe)

theorem measurable_childState : Measurable (fun q : Code × State => childState q.1 q.2) := by
  have hsp : Measurable (fun q : Code × ℕ => q.1.elim (fun _ => Sum.inl ())
      (fun w => (Sum.inr (Sum.inr (fun n => w.val (q.2+n))) : Child))) := by
    have hr : Measurable (fun q : Spine 0 × ℕ =>
        (Sum.inr (Sum.inr (fun n => q.1.val (q.2+n))) : Child)) :=
      measurable_inr.comp (measurable_inr.comp measurable_suffix)
    have he := ((measurable_const : Measurable (fun _ : FiniteTree × ℕ => (Sum.inl () : Child))).sumElim hr).comp
      (MeasurableEquiv.sumProdDistrib FiniteTree (Spine 0) ℕ).measurable
    convert he using 1
    funext q
    rcases q with ⟨c,k⟩
    cases c <;> rfl
  have hf : Measurable (fun q : Code × FiniteTree => (Sum.inr (Sum.inl q.2) : Child)) :=
    measurable_inr.comp (measurable_inl.comp measurable_snd)
  have he := (hf.sumElim hsp).comp (MeasurableEquiv.prodSumDistrib Code FiniteTree ℕ).measurable
  convert he using 1
  funext q
  rcases q with ⟨c,st⟩
  cases st <;> rfl

theorem measurable_child (path : List Bool) : Measurable (fun c : Code => child c path) := by
  have hh : Measurable (fun q : Code × Outcome =>
      q.2.elim (fun _ => Sum.inl ()) (fun r => childState q.1 r.1)) := by
    have hr : Measurable (fun q : Code × (State × ℝ) => childState q.1 q.2.1) :=
      measurable_childState.comp (measurable_fst.prodMk measurable_snd.fst)
    have he := ((measurable_const : Measurable (fun _ : Code × Unit => (Sum.inl () : Child))).sumElim hr).comp
      (MeasurableEquiv.prodSumDistrib Code Unit (State × ℝ)).measurable
    convert he using 1
    funext q
    rcases q with ⟨c,out⟩
    cases out <;> rfl
  exact hh.comp (measurable_id.prodMk (measurable_run path))

/-- Every original finite coordinate and original infinite suffix agrees,
including invalid paths/cemetery. This is not just equality of leaf counts. -/
theorem child_eq_original (c : Code) (path : List Bool) : child c path=originalChild c path := by
  unfold child originalChild
  rw [←semantic_run]
  cases he : run c path with
  | inl u => rfl
  | inr q =>
    rcases q with ⟨st,L⟩
    cases st with
    | inl F =>
      change Sum.inr (Sum.inl F)=Sum.inr (Sum.inl (packAngleTree (decode F.1 F.2)))
      rw [pack_decode]
    | inr k => rfl

end WP.V5.Brownian.BC.PackedTrace
