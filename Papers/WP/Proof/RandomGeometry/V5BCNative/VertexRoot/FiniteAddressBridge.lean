import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.FiniteIndices

/-! Exact equivalence with the frozen geometric address carrier. In
particular finite address enumeration/cardinality need no classical Source. -/
noncomputable section
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

def eraseAngles (t : AngleTree) : Shape := t.map (fun _ => ())

theorem eraseAngles_decode (s : Shape) : ∀ x, eraseAngles (decode s x) = s := by
  induction s with
  | nil => intro x; rfl
  | node u l r hl hr =>
    cases u
    intro x
    change BinaryTree.node () (eraseAngles (decode l (leftCoordinates l r x)))
      (eraseAngles (decode r (rightCoordinates l r x))) = _
    rw [hl, hr]

def stateShape : TraceState → Option Shape
  | .finite t => some (eraseAngles t)
  | .spine _ => none

def projectState (state : Option (TraceState × ℝ)) : Option Shape :=
  state.bind (fun q => stateShape q.1)

theorem traceStep_shape (t : FiniteTree) (b : Bool) (state : Option (TraceState × ℝ)) :
    projectState (state.bind (fun q => (nextState (.inl t) b q.1).map
      (fun r => (r.1,q.2+r.2)))) = (projectState state).bind (childShape b) := by
  cases state with
  | none => rfl
  | some q =>
    rcases q with ⟨st,label⟩
    cases st with
    | spine k => rfl
    | finite a =>
      cases a with
      | nil => rfl
      | node ab l r => cases b <;> rfl

theorem trace_shape (t : FiniteTree) (path : List Bool) :
    projectState (trace (.inl t) path) = shapeAfter t.1 path := by
  have hf : ∀ (p : List Bool) (state : Option (TraceState × ℝ)),
      projectState (p.foldl (fun state b => state.bind (fun q =>
        (nextState (.inl t) b q.1).map (fun r => (r.1,q.2+r.2)))) state) =
      p.foldl (fun state b => state.bind (childShape b)) (projectState state) := by
    intro p
    induction p with
    | nil => intro state; rfl
    | cons b p ih =>
      intro state
      simp only [List.foldl_cons]
      rw [ih, traceStep_shape]
  rw [trace, hf, shapeAfter]
  congr 1
  change some (eraseAngles (decode t.1 t.2)) = some t.1
  rw [eraseAngles_decode]

theorem nextState_finite (t : FiniteTree) (b : Bool) (st : TraceState)
    (q : TraceState × ℝ) (h : nextState (.inl t) b st = some q) :
    ∃ a, q.1 = TraceState.finite a := by
  cases st with
  | spine k => simp [nextState] at h
  | finite a =>
    cases a with
    | nil => simp [nextState] at h
    | node ab l r =>
      cases b <;> simp only [nextState, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      · subst q; exact ⟨l,rfl⟩
      · subst q; exact ⟨r,rfl⟩

theorem trace_finite (t : FiniteTree) (path : List Bool) (q : TraceState × ℝ)
    (h : trace (.inl t) path = some q) : ∃ a, q.1 = TraceState.finite a := by
  induction path using List.reverseRecOn with
  | nil =>
    simp only [trace, List.foldl_nil, initialState, Option.some.injEq] at h
    subst q
    exact ⟨_,rfl⟩
  | append_singleton p b ih =>
    change List.foldl _ _ (p ++ [b]) = some q at h
    rw [List.foldl_append] at h
    change (trace (.inl t) p).bind (fun z => (nextState (.inl t) b z.1).map
      (fun r => (r.1,z.2+r.2))) = some q at h
    cases hp : trace (.inl t) p with
    | none => simp [hp] at h
    | some z =>
      cases hn : nextState (.inl t) b z.1 with
      | none => simp [hp,hn] at h
      | some r =>
        simp only [hp, Option.bind_some, hn, Option.map_some, Option.some.injEq] at h
        subst q
        exact nextState_finite t b z.1 r hn

theorem finite_validAddress_iff (t : FiniteTree) (p : List Bool) :
    ValidAddress (.inl t) p ↔ HasAddress t.1 p := by
  unfold ValidAddress HasAddress
  rw [← trace_shape]
  cases hp : trace (.inl t) p with
  | none => rfl
  | some q =>
    obtain ⟨a,ha⟩ := trace_finite t p q hp
    simp [projectState, ha, stateShape]

def vertexIndexToAddress (t : FiniteTree) : VertexIndex t.1 → Vertex (.inl t) :=
  Sum.elim (fun _ => rootVertex (.inl t)) (fun i => addressVertex (.inl t)
    (nodeAddress t.1 i) ((finite_validAddress_iff t _).mpr (nodeAddress_valid t.1 i)))

theorem vertexIndexToAddress_injective (t : FiniteTree) :
    Function.Injective (vertexIndexToAddress t) := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg Sum.inl (Subsingleton.elim _ _)
  · have he := congrArg Subtype.val h
    cases he
  · have he := congrArg Subtype.val h
    cases he
  · have he := congrArg Subtype.val h
    change some (nodeAddress t.1 i) = some (nodeAddress t.1 j) at he
    exact congrArg Sum.inr (nodeAddress_injective t.1 (Option.some.inj he))

theorem vertexIndexToAddress_surjective (t : FiniteTree) :
    Function.Surjective (vertexIndexToAddress t) := by
  intro v
  cases hv : v.val with
  | none =>
    refine ⟨Sum.inl (), ?_⟩
    apply Subtype.ext
    exact hv.symm
  | some p =>
    have hp : ValidAddress (.inl t) p := by simpa only [hv] using v.property
    obtain ⟨i,hi⟩ := nodeAddress_surjective t.1 p ((finite_validAddress_iff t p).mp hp)
    refine ⟨Sum.inr i, ?_⟩
    apply Subtype.ext
    change some (nodeAddress t.1 i) = v.val
    rw [hi,hv]

def vertexIndexEquiv (t : FiniteTree) : VertexIndex t.1 ≃ Vertex (.inl t) :=
  Equiv.ofBijective (vertexIndexToAddress t)
    ⟨vertexIndexToAddress_injective t,vertexIndexToAddress_surjective t⟩

instance actualFiniteVertex_fintype (t : FiniteTree) : Fintype (Vertex (.inl t)) :=
  Fintype.ofEquiv (VertexIndex t.1) (vertexIndexEquiv t)

theorem actualFiniteVertex_card (t : FiniteTree) :
    Nat.card (Vertex (.inl t)) = 2 * t.1.numLeaves := by
  rw [← Nat.card_congr (vertexIndexEquiv t), vertexIndex_card]

end WP.V5.Brownian.BC.VertexRoot
