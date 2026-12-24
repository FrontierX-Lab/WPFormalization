import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.Gauge

/-! Strict actual angle cells/spines supply every positivity condition used
in the literal recentering computation. No extra positivity Source premise. -/
noncomputable section
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

def PositiveAngles : AngleTree → Prop :=
  BinaryTree.rec True (fun ab _ _ hl hr =>
    0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 + ab.2 < Real.pi ∧ hl ∧ hr)

theorem decode_positive (s : Shape) : ∀ θ x, StrictAdmissible θ s x →
    PositiveAngles (decode s x) := by
  induction s with
  | nil => intro θ x h; trivial
  | node u l r hl hr =>
    cases u
    intro θ x h
    obtain ⟨_, _, ha, hb, _, hab, hleft, hright⟩ := h
    exact ⟨ha, hb, hab, hl _ _ hleft, hr _ _ hright⟩

def StatePositive (c : Code) : TraceState → Prop
  | .finite t => PositiveAngles t
  | .spine _ => True

def ValidCode : Code → Prop
  | .inl t => StrictAdmissible 0 t.1 t.2
  | .inr _ => True

theorem initialState_positive (c : Code) (hc : ValidCode c) : StatePositive c (initialState c) := by
  cases c with
  | inl t => exact decode_positive _ _ _ hc
  | inr w => trivial

theorem nextState_positive (c : Code) (b : Bool) (st : TraceState)
    (hs : StatePositive c st) (q : TraceState × ℝ)
    (hq : nextState c b st = some q) : StatePositive c q.1 := by
  cases st with
  | finite t =>
    cases t with
    | nil => simp [nextState] at hq
    | node ab l r =>
      change 0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 + ab.2 < Real.pi ∧
        PositiveAngles l ∧ PositiveAngles r at hs
      cases b <;> simp only [nextState, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hq
      · subst q; exact hs.2.2.2.1
      · subst q; exact hs.2.2.2.2
  | spine k =>
    cases c with
    | inl t => simp [nextState] at hq
    | inr w =>
      dsimp [nextState] at hq
      split at hq
      · cases hq; trivial
      · cases hq
        exact decode_positive _ _ _ (w.property k).2.2.2.2

theorem nodeAngles_positive (c : Code) (st : TraceState) (hs : StatePositive c st)
    (ab : ℝ × ℝ) (he : nodeAngles c st = some ab) :
    0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 + ab.2 < Real.pi := by
  cases st with
  | finite t =>
    cases t with
    | nil => simp [nodeAngles] at he
    | node cd l r =>
      simp only [nodeAngles, Option.some.injEq] at he
      subst ab
      exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  | spine k =>
    cases c with
    | inl t => simp [nodeAngles] at he
    | inr w =>
      simp only [nodeAngles, Option.some.injEq] at he
      subst ab
      have h := w.property k
      dsimp [spineAngles]
      split
      · exact ⟨h.2.1, h.1, by simpa only [add_comm] using h.2.2.2.1⟩
      · exact ⟨h.1, h.2.1, h.2.2.2.1⟩

theorem traceStep_positive (c : Code) (b : Bool) (state : Option (TraceState × ℝ))
    (hp : ∀ q, state = some q → StatePositive c q.1) :
    ∀ r, (state.bind (fun q => (nextState c b q.1).map
      (fun r => (r.1, q.2 + r.2)))) = some r → StatePositive c r.1 := by
  intro r hr
  cases state with
  | none => simp at hr
  | some q =>
    have hq := hp q rfl
    cases hn : nextState c b q.1 with
    | none => simp [hn] at hr
    | some z =>
      simp only [Option.bind_some, hn, Option.map_some, Option.some.injEq] at hr
      subst r
      exact nextState_positive c b q.1 hq z hn

theorem trace_positive (c : Code) (hc : ValidCode c) (path : List Bool)
    (q : TraceState × ℝ) (ht : trace c path = some q) : StatePositive c q.1 := by
  have hf : ∀ (p : List Bool) (state : Option (TraceState × ℝ)),
      (∀ q, state = some q → StatePositive c q.1) →
      ∀ q, p.foldl (fun state b => state.bind (fun q =>
        (nextState c b q.1).map (fun r => (r.1, q.2 + r.2)))) state = some q →
          StatePositive c q.1 := by
    intro p
    induction p with
    | nil => intro state hs q hq; exact hs q hq
    | cons b p ih =>
      intro state hs q hq
      apply ih _ (traceStep_positive c b state hs) q hq
  apply hf path _ ?_ q ht
  intro r hr
  cases hr
  exact initialState_positive c hc

theorem vertexAngles_positive (c : Code) (hc : ValidCode c) (v : Vertex c)
    (ab : ℝ × ℝ) (he : vertexAngles c v = some ab) :
    0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 + ab.2 < Real.pi := by
  cases hv : v.val with
  | none => simp [vertexAngles, hv] at he
  | some p =>
    cases ht : trace c p with
    | none => simp [vertexAngles, hv, ht] at he
    | some q =>
      have hp := trace_positive c hc p q ht
      simp only [vertexAngles, hv, Option.bind_some, ht] at he
      exact nodeAngles_positive c q.1 hp ab he

theorem vertexLambdas_positive (c : Code) (hc : ValidCode c)
    (v : Vertex c) (j : Fin 3) : 0 < vertexLambdas c v j := by
  unfold vertexLambdas
  cases he : vertexAngles c v with
  | none => exact Real.exp_pos _
  | some ab =>
    obtain ⟨ha, hb, hab⟩ := vertexAngles_positive c hc v ab he
    have hs : 0 < Real.sin (ab.1 + ab.2) :=
      Real.sin_pos_of_mem_Ioo ⟨add_pos ha hb, hab⟩
    have hsa : 0 < Real.sin ab.1 := Real.sin_pos_of_mem_Ioo ⟨ha, by linarith⟩
    have hsb : 0 < Real.sin ab.2 := Real.sin_pos_of_mem_Ioo ⟨hb, by linarith⟩
    have hL : 0 < incomingLambda c v := Real.exp_pos _
    split_ifs <;> positivity

theorem actual_tree_pairing_recentered (c : Code) (hc : ValidCode c)
    (m : VertexCorner c) (v w : Vertex c) (j k : Fin 3) (t : ℝ) :
    triangleSide k (rerootedVertexCentre c m v j + rerootedVertexCentre c m w k - t) =
      triangleSide k (vertexCentre c v j + vertexCentre c w k - t) :=
  tree_pairing_recentered c m (vertexLambdas_positive c hc) v w j k t

end WP.V5.Brownian.BC.VertexRoot
