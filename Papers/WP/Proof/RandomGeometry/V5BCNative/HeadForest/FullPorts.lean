import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadForest.BlackIndex

/-! The full black ports consist of saved downward cut descendants plus the
ORIGINAL incoming one-leaf child exactly when that incoming leaf is black.
The incoming red physical leaf is never duplicated as a child. -/
noncomputable section
namespace WP.V5.Brownian.BC.HeadForest
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentCuts

def IncomingBlack : Bool→Type := Bool.rec Unit Empty
instance incomingBlack_fintype : (b : Bool) → Fintype (IncomingBlack b) :=
  Bool.rec (inferInstanceAs (Fintype Unit)) (inferInstanceAs (Fintype Empty))
instance incomingBlack_subsingleton : (b : Bool) → Subsingleton (IncomingBlack b) :=
  Bool.rec (inferInstanceAs (Subsingleton Unit)) (inferInstanceAs (Subsingleton Empty))

def fullBlackLeaf (c : CroppedTree) (b : Bool) : IncomingBlack b⊕BlackIndex c → LeafIndex (skeletonCell c).1 :=
  Sum.elim (fun _ => Sum.inl ()) (fun i => Sum.inr (blackLeafNode c i))

theorem fullBlackLeaf_injective (c : CroppedTree) (b : Bool) : Function.Injective (fullBlackLeaf c b) := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (Subsingleton.elim _ _)
    | inr j => cases h
  | inr i =>
    cases j with
    | inl j => cases h
    | inr j => exact congrArg Sum.inr (blackLeafNode_injective c (Sum.inr.inj h))

theorem fullBlackLeaf_not_red (c : CroppedTree) (b : Bool) (i : IncomingBlack b⊕BlackIndex c) :
    (candidatePatch c b).redLeaf≠some (fullBlackLeaf c b i) := by
  cases i with
  | inl i =>
    cases b with
    | false => cases he : firstRed c <;> simp [candidatePatch,fullBlackLeaf,he]
    | true => exact Empty.elim i
  | inr i =>
    cases b with
    | true => simp [candidatePatch,fullBlackLeaf]
    | false =>
      intro h
      cases he : firstRed c with
      | none => simp [candidatePatch,fullBlackLeaf,he] at h
      | some j =>
        have hj : j=blackLeafNode c i := by simpa [candidatePatch,fullBlackLeaf,he] using h
        have hr : redLeafAt c (blackLeafNode c i) := hj ▸ firstRed_sound c j he
        exact blackLeafNode_not_red c i hr

def fullBlackPort (c : CroppedTree) (b : Bool) : IncomingBlack b⊕BlackIndex c → BlackPort (candidatePatch c b) :=
  fun i => ⟨fullBlackLeaf c b i,fullBlackLeaf_not_red c b i⟩

theorem fullBlackPort_injective (c : CroppedTree) (b : Bool) : Function.Injective (fullBlackPort c b) := by
  intro i j h
  exact fullBlackLeaf_injective c b (congrArg Subtype.val h)

theorem fullBlackPort_surjective (c : CroppedTree) (b : Bool)
    (hc : retainedRedLeaves c≤1) (hin : b=true → retainedRedLeaves c=0) :
    Function.Surjective (fullBlackPort c b) := by
  rintro ⟨i,hi⟩
  cases i with
  | inl i =>
    cases i
    cases b with
    | false => exact ⟨Sum.inl (),Subtype.ext rfl⟩
    | true => exact (hi rfl).elim
  | inr i =>
    have hn : ¬redLeafAt c i := by
      intro hr
      cases b with
      | false =>
        have he := firstRed_complete c hc i hr
        apply hi
        change (firstRed c).map Sum.inr=some (Sum.inr i)
        rw [he]
        rfl
      | true =>
        have hp := redLeafAt_positive c i hr
        have hz := hin rfl
        omega
    obtain ⟨j,hj⟩ := blackLeafNode_surjective_nonred c i hn
    exact ⟨Sum.inr j,Subtype.ext (congrArg Sum.inr hj)⟩

def fullBlackPortEquiv (c : CroppedTree) (b : Bool)
    (hc : retainedRedLeaves c≤1) (hin : b=true → retainedRedLeaves c=0) :
    IncomingBlack b⊕BlackIndex c ≃ BlackPort (candidatePatch c b) :=
  Equiv.ofBijective (fullBlackPort c b)
    ⟨fullBlackPort_injective c b,fullBlackPort_surjective c b hc hin⟩

end WP.V5.Brownian.BC.HeadForest
