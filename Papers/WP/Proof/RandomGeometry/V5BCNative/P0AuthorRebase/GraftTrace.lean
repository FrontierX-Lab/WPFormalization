import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftValid
import Papers.WP.Proof.RandomGeometry.V5BCNative.BoundaryPayload.FiniteTrace

/-! The trace fold propagates the same labels at every cubic vertex and black port. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry
open MeasureTheory Set Function

open HeadBlob

def Tracks (c : Code) (z : TraceState) (s : Shape) (x : Coordinates s)
    (A : LeafNodeIndex s → TraceState → Prop) : Prop :=
  (∀ i : CubicIndex s, ∀ L : ℝ,
    observeFrom c (z,L) (nodeAddress s (embedCubicNode s i)) =
    observeFrom c (.finite (decode s x),L) (nodeAddress s (embedCubicNode s i))) ∧
  ∀ j : LeafNodeIndex s, ∀ L : ℝ, ∃ q : TraceState, A j q ∧
    traceFrom c (z,L) (nodeAddress s (embedLeafNode s j)) =
      some (q, ((traceFrom c (.finite (decode s x),L)
        (nodeAddress s (embedLeafNode s j))).map Prod.snd).getD 0)

theorem tracks_nil (c : Code) (z : TraceState) (x : Coordinates .nil)
    (A : LeafNodeIndex .nil → TraceState → Prop) (h : A () z) :
    Tracks c z .nil x A := by
  refine ⟨fun i => Empty.elim i,?_⟩
  intro j L
  cases j
  exact ⟨z,h,rfl⟩

theorem trace_step (c : Code) (b : Bool) (z q : TraceState) (δ : ℝ)
    (h : nextState c b z = some (q, δ)) (L : ℝ) (p : List Bool) :
    traceFrom c (z,L) (b::p) = traceFrom c (q,L+δ) p := by
  simp only [traceFrom,List.foldl_cons,Option.bind_some,h,Option.map_some]

theorem tracks_node (c : Code) (z : TraceState) (l r : Shape)
    (x : Coordinates (.node () l r)) (A : LeafNodeIndex (.node () l r) → TraceState → Prop)
    (L R : TraceState)
    (ha : nodeAngles c z = some (firstAngles l r x))
    (hl : nextState c false z =
      some (L, leftLabelIncrement (firstAngles l r x).1 (firstAngles l r x).2))
    (hr : nextState c true z =
      some (R, rightLabelIncrement (firstAngles l r x).1 (firstAngles l r x).2))
    (hL : Tracks c L l (leftCoordinates l r x) (fun j => A (.inl j)))
    (hR : Tracks c R r (rightCoordinates l r x) (fun j => A (.inr j))) :
    Tracks c z (.node () l r) x A := by
  have h₁ := trace_step c _ _ _ _ hl
  have h₂ := trace_step c _ _ _ _ hr
  constructor
  · rintro (i | i | i) u
    · change some (nodeAngles c z,u) = some (some (firstAngles l r x),u)
      rw [ha]
    · change observeFrom c (z,u) (false::_) = _
      unfold observeFrom
      rw [h₁]
      exact hL.1 i _
    · change observeFrom c (z,u) (true::_) = _
      unfold observeFrom
      rw [h₂]
      exact hR.1 i _
  · rintro (i|i) u
    · change ∃ q, A (.inl i) q ∧ traceFrom c (z,u) (false::_) = _
      simp only [h₁]
      exact hL.2 i _
    · change ∃ q, A (.inr i) q ∧ traceFrom c (z,u) (true::_) = _
      simp only [h₂]
      exact hR.2 i _

def entry (t : FiniteTree) : TraceState := .finite (decode t.1 t.2)

theorem graft_tracks (c : Code) (s : Shape) (x : Coordinates s)
    (f : LeafNodeIndex s → FiniteTree) (A : LeafNodeIndex s → TraceState → Prop)
    (h : ∀ i, A i (entry (f i))) :
    Tracks c (entry (graft s x f)) s x A := by
  induction s with
  | nil => exact tracks_nil c _ _ _ (h ())
  | node u l r hl hr =>
    cases u
    have he (ab : ℝ × ℝ) (L R : FiniteTree) : entry (joinTrees ab L R) =
        .finite (.node ab (decode L.1 L.2) (decode R.1 R.2)) :=
      congrArg TraceState.finite (ComponentPruning.decode_joinCell ab L R)
    rw [graft_node,he]
    refine tracks_node _ _ _ _ _ _ (entry (graft l (leftCoordinates l r x)
      (fun j => f (.inl j)))) (entry (graft r (rightCoordinates l r x)
      (fun j => f (.inr j)))) rfl rfl rfl ?_ ?_
    · exact hl _ _ _ fun j => h (.inl j)
    · exact hr _ _ _ fun j => h (.inr j)

end WP.V5.Brownian.BC.P0AuthorRebase
