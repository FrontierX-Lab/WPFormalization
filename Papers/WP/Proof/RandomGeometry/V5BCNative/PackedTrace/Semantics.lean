import Papers.WP.Proof.RandomGeometry.V5BCNative.PackedTrace.Measurable

/-! Exact comparison to the original actual labelled trace, including
cemetery, finite shape/coordinates and the original infinite source index. -/
noncomputable section
namespace WP.V5.Brownian.BC.PackedTrace
open Common ComponentPruning
open WP.V5.Brownian.BC.Geometry

theorem semantic_next (c : Code) (b : Bool) (st : State) :
    semanticOutcome (next c b st)=nextState c b (semanticState st) := by
  cases st with
  | inl F =>
    rcases F with ⟨s,x⟩
    cases s with
    | nil => rfl
    | node u l r => cases u;cases b <;> rfl
  | inr k =>
    cases c with
    | inl F => rfl
    | inr w =>
      change semanticOutcome (if b == !(w.val k).1 then _ else _)=
        (if b == !(w.val k).1 then _ else _)
      split <;> rfl

theorem semantic_advance (c : Code) (b : Bool) (out : Outcome) :
    semanticOutcome (advance c b out)=
      (semanticOutcome out).bind (fun q =>
        (nextState c b q.1).map (fun r => (r.1,q.2+r.2))) := by
  cases out with
  | inl z => rfl
  | inr q =>
    change semanticOutcome (advance c b (Sum.inr q))=
      (nextState c b (semanticState q.1)).map (fun r => (r.1,q.2+r.2))
    rw [←semantic_next]
    cases he : next c b q.1 <;> simp only [advance,he,semanticOutcome,Sum.elim_inr,Sum.elim_inl]
    <;> rfl

/-- No distributional identification: these are the SAME deterministic
original Code trace, every complete finite child, and exact inherited label. -/
theorem semantic_run (c : Code) (path : List Bool) :
    semanticOutcome (run c path)=trace c path := by
  have hf : ∀ (p : List Bool) (out : Outcome),
      semanticOutcome (p.foldl (fun state b => advance c b state) out)=
        p.foldl (fun state b => state.bind (fun q =>
          (nextState c b q.1).map (fun r => (r.1,q.2+r.2)))) (semanticOutcome out) := by
    intro p
    induction p with
    | nil => intro out;rfl
    | cons b p ih =>
      intro out
      simp only [List.foldl_cons]
      rw [ih,semantic_advance]
  unfold run trace
  rw [hf]
  cases c <;> rfl

theorem semanticState_injective : Function.Injective semanticState := by
  intro s t he
  cases s with
  | inl F =>
    cases t with
    | inl G =>
      have ht : decode F.1 F.2=decode G.1 G.2 := TraceState.finite.inj he
      have hp := congrArg packAngleTree ht
      rw [pack_decode,pack_decode] at hp
      exact congrArg Sum.inl hp
    | inr k => cases he
  | inr k =>
    cases t with
    | inl G => cases he
    | inr l => exact congrArg Sum.inr (TraceState.spine.inj he)

theorem semanticOutcome_injective : Function.Injective semanticOutcome := by
  intro s t he
  cases s with
  | inl u => cases t <;> first | rfl | cases he
  | inr q =>
    cases t with
    | inl u => cases he
    | inr r =>
      have hh := Option.some.inj he
      have hs : q.1=r.1 := semanticState_injective (congrArg (fun z : TraceState × ℝ => z.1) hh)
      have hL : q.2=r.2 := congrArg (fun z : TraceState × ℝ => z.2) hh
      exact congrArg Sum.inr (Prod.ext hs hL)

end WP.V5.Brownian.BC.PackedTrace
