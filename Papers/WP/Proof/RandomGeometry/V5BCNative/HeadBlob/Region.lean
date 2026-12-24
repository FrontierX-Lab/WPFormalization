import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.WindowTrace

noncomputable section
namespace WP.V5.Brownian.BC.HeadBlob
open WP.V5.Brownian.BC.Geometry VertexRoot FirstCut Common Set

def pathSnapshot (c : Code) (p : List Bool) : Option (Option (ℝ × ℝ) × ℝ) :=
  (trace c p).map (fun q => (nodeAngles c q.1,q.2))

theorem graft_snapshot (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T)
    (p : List Bool) (hp : ¬ (spinePath w h).IsPrefix p) :
    pathSnapshot (.inl t) p = pathSnapshot (.inr w) p := by
  have hs : stepWindow w 0 h = takePrefix h w.val := by
    funext j
    simp only [stepWindow,takePrefix,Nat.zero_add]
  have he := observe_graft_window w (.inl t) 0 h T 0 p
    (by simpa only [directionWindow_zero_start] using hp)
  rw [hs] at he
  simpa only [observeFrom,traceFrom,pathSnapshot,trace,initialState,ht] using he

theorem snapshot_valid (c : Code) (p : List Bool) :
    (pathSnapshot c p).isSome = (trace c p).isSome := by
  simp [pathSnapshot]

theorem graft_valid_iff (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T)
    (p : List Bool) (hp : ¬ (spinePath w h).IsPrefix p) :
    ValidAddress (.inl t) p ↔ ValidAddress (.inr w) p := by
  unfold ValidAddress
  rw [← snapshot_valid,← snapshot_valid,graft_snapshot w t h T ht p hp]

/-- Vertices in the observed region of the SAME original Code. The root
leaf `none` is retained, and the terminal child region is excluded. -/
abbrev OutsideVertices (c : Code) (a : List Bool) :=
  {v : Vertex c // ¬ Below c a v}

def graftOutsideEquiv (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) :
    OutsideVertices (.inl t) (spinePath w h) ≃ OutsideVertices (.inr w) (spinePath w h) where
  toFun v :=
    ⟨⟨v.val.val,by
      cases he : v.val.val with
      | none => trivial
      | some p =>
        apply (graft_valid_iff w t h T ht p (fun hp => v.property ⟨p,he,hp⟩)).mp
        simpa only [he] using v.val.property⟩,
      by rintro ⟨p,hp,hpre⟩;exact v.property ⟨p,hp,hpre⟩⟩
  invFun v :=
    ⟨⟨v.val.val,by
      cases he : v.val.val with
      | none => trivial
      | some p =>
        apply (graft_valid_iff w t h T ht p (fun hp => v.property ⟨p,he,hp⟩)).mpr
        simpa only [he] using v.val.property⟩,
      by rintro ⟨p,hp,hpre⟩;exact v.property ⟨p,hp,hpre⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem graftOutsideEquiv_address (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T)
    (v : OutsideVertices (.inl t) (spinePath w h)) :
    (graftOutsideEquiv w t h T ht v).val.val = v.val.val := rfl

theorem snapshot_vertex_data (c d : Code) (v : Vertex c) (u : Vertex d)
    (ha : v.val = u.val)
    (hs : ∀ p : List Bool, v.val = some p → pathSnapshot c p = pathSnapshot d p) :
    vertexAngles c v = vertexAngles d u ∧ incomingLabel c v = incomingLabel d u := by
  cases he : v.val with
  | none =>
    have hu : u.val = none := ha.symm.trans he
    simp [vertexAngles,incomingLabel,he,hu]
  | some p =>
    have hu : u.val = some p := ha.symm.trans he
    have hh := hs p he
    have h₁ := congrArg (fun q => q.bind Prod.fst) hh
    have h₂ := congrArg (fun q => (q.map Prod.snd).getD 0) hh
    constructor
    · simpa only [vertexAngles,he,hu,Option.bind_some,pathSnapshot,Option.bind_map,Function.comp_def] using h₁
    · simpa only [incomingLabel,he,hu,Option.bind_some,pathSnapshot,Option.map_map,Function.comp_def] using h₂

theorem graftOutsideEquiv_data (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T)
    (v : OutsideVertices (.inl t) (spinePath w h)) :
    vertexAngles (.inl t) v.val = vertexAngles (.inr w) (graftOutsideEquiv w t h T ht v).val ∧
    incomingLabel (.inl t) v.val = incomingLabel (.inr w) (graftOutsideEquiv w t h T ht v).val := by
  apply snapshot_vertex_data (.inl t) (.inr w) v.val (graftOutsideEquiv w t h T ht v).val rfl
  intro p hp
  exact graft_snapshot w t h T ht p (fun hh => v.property ⟨p,hp,hh⟩)

theorem graftOutsideEquiv_lambdas (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T)
    (v : OutsideVertices (.inl t) (spinePath w h)) :
    vertexLambdas (.inl t) v.val = vertexLambdas (.inr w) (graftOutsideEquiv w t h T ht v).val := by
  have hh := graftOutsideEquiv_data w t h T ht v
  funext j
  simp only [vertexLambdas,incomingLambda,hh.1,hh.2]


theorem same_address_adjacent (c d : Code) (v w : Vertex c) (v' w' : Vertex d)
    (hv : v.val = v'.val) (hw : w.val = w'.val) (j k : Fin 3) :
    AdjacentSides c v j w k ↔ AdjacentSides d v' j w' k := by
  simp only [AdjacentSides,hv,hw]

theorem graftOutsideEquiv_nonobtuse (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T)
    (v : OutsideVertices (.inl t) (spinePath w h)) (j : Fin 3) :
    NonobtuseHalf (.inl t) v.val j ↔
      NonobtuseHalf (.inr w) (graftOutsideEquiv w t h T ht v).val j := by
  have hd := graftOutsideEquiv_data w t h T ht v
  have hL := graftOutsideEquiv_lambdas w t h T ht v
  simp only [NonobtuseHalf,hd.1,hL]

theorem graftOutsideEquiv_cut (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T)
    (v u : OutsideVertices (.inl t) (spinePath w h)) (j k : Fin 3) :
    CutPair (.inl t) v.val j u.val k ↔
      CutPair (.inr w) (graftOutsideEquiv w t h T ht v).val j
        (graftOutsideEquiv w t h T ht u).val k := by
  have h₁ := same_address_adjacent (.inl t) (.inr w) v.val u.val
    (graftOutsideEquiv w t h T ht v).val (graftOutsideEquiv w t h T ht u).val rfl rfl j k
  have h₂ := same_address_adjacent (.inl t) (.inr w) u.val v.val
    (graftOutsideEquiv w t h T ht u).val (graftOutsideEquiv w t h T ht v).val rfl rfl k j
  simp only [CutPair,Paired,h₁,h₂,graftOutsideEquiv_nonobtuse w t h T ht v j,
    graftOutsideEquiv_nonobtuse w t h T ht u k]

theorem graftOutsideEquiv_noncut (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T)
    (v u : OutsideVertices (.inl t) (spinePath w h)) :
    NoncutNeighbours (.inl t) v.val u.val ↔
      NoncutNeighbours (.inr w) (graftOutsideEquiv w t h T ht v).val
        (graftOutsideEquiv w t h T ht u).val := by
  unfold NoncutNeighbours Paired
  apply exists_congr
  intro j
  apply exists_congr
  intro k
  rw [same_address_adjacent (.inl t) (.inr w) v.val u.val
      (graftOutsideEquiv w t h T ht v).val (graftOutsideEquiv w t h T ht u).val rfl rfl,
    same_address_adjacent (.inl t) (.inr w) u.val v.val
      (graftOutsideEquiv w t h T ht u).val (graftOutsideEquiv w t h T ht v).val rfl rfl,
    graftOutsideEquiv_nonobtuse w t h T ht v j,graftOutsideEquiv_nonobtuse w t h T ht u k]

end WP.V5.Brownian.BC.HeadBlob
