import Papers.WP.Proof.RandomGeometry.V5BCNative.NativePortPayload.Incidence

/-! The actual pre-cut spine lies in the whole root component precisely
when the original incoming red-root edge is uncut. -/
noncomputable section
namespace WP.V5.Brownian.BC.NativePortPayload
open Common FirstCut RootLeaf P0UncutRoot VertexRoot
open WP.V5.Brownian.BC.Geometry

lemma uncut_root_spine_zero (w : Spine 0) (hn : ¬incomingCut w) :
    blobProjection (.inr w) (spineVertex w 0)=blobProjection (.inr w) (rootVertex _) := by
  have hp : Paired (.inr w) (rootVertex _) 0 (spineVertex w 0) 0 :=
    Or.inl ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  have he : NoncutNeighbours (.inr w) (rootVertex _) (spineVertex w 0) := by
    refine ⟨0,0,hp,?_⟩
    intro h
    exact hn ⟨hp,h⟩
  exact ((blobProjection_eq_iff (.inr w) (rootVertex _) (spineVertex w 0)).mpr
    (.rel _ _ he)).symm

/-- No one-step stopping-time claim: this is the literal geometric first
cut predicate and its complete pre-cut connectivity. -/
theorem spine_before_first_in_root (w : Spine 0) (i : ℕ)
    (hi : firstLiteralSpineCut w=(i : ℕ∞)) (hn : ¬incomingCut w) :
    ∀ m : ℕ, m ≤ i → blobProjection (.inr w) (spineVertex w m)=
      blobProjection (.inr w) (rootVertex _) := by
  have hprev := (firstLiteralSpineCut_ge_iff w i).mp hi.ge
  intro m
  induction m with
  | zero => intro _;exact uncut_root_spine_zero w hn
  | succ m ih =>
    intro hm
    have hp : Paired (.inr w) (spineVertex w m) (continuationPort (w.val m))
        (spineVertex w (m+1)) 0 := Or.inl (adjacent_spineVertices w m)
    have he : NoncutNeighbours (.inr w) (spineVertex w m) (spineVertex w (m+1)) := by
      refine ⟨continuationPort (w.val m),0,hp,?_⟩
      intro h
      exact hprev m (by omega) ⟨hp,h⟩
    have hb := (blobProjection_eq_iff (.inr w) (spineVertex w m) (spineVertex w (m+1))).mpr
      (.rel _ _ he)
    exact hb.symm.trans (ih (by omega))

end WP.V5.Brownian.BC.NativePortPayload
