import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentOriginal.OriginalRange

/-! OWN label preservation for the literal finite crop/restoration. This
inline fold is exactly the existing Code.trace, with its actual log-sine
increments; no label observable or gauge identification is a field. -/
noncomputable section
namespace WP.V5.Brownian.BC.RecordRootSupport
open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentOriginal
open WP.V5.Brownian.BC.Geometry

/-- All fixed skeleton nodes, including the black stub's actual original
endpoint, have the same inherited label in the original restored tree. -/
theorem restore_label_fold (q : CroppedTree) : ∀ (c d : Code) (L : ℝ)
    (i : NodeIndex (skeletonCell q).1),
    (((nodeAddress (skeletonCell q).1 i).foldl (fun state b => state.bind (fun z =>
      (nextState c b z.1).map (fun r => (r.1,z.2+r.2)))) (some (.finite (restore q),L))).map Prod.snd)=
    (((nodeAddress (skeletonCell q).1 i).foldl (fun state b => state.bind (fun z =>
      (nextState d b z.1).map (fun r => (r.1,z.2+r.2)))) (some (.finite (skeleton q),L))).map Prod.snd) := by
  induction q with
  | redLeaf => intro c d L i;rfl
  | blackLeaf T => intro c d L i;rfl
  | cubic ab l r hl hr =>
    intro c d L i
    rcases i with i | (i | i)
    · rfl
    · change (((nodeAddress (skeletonCell l).1 i).foldl (fun state b => state.bind (fun z =>
        (nextState c b z.1).map (fun r => (r.1,z.2+r.2))))
          (some (.finite (restore l),L+leftLabelIncrement ab.1 ab.2))).map Prod.snd)=_
      exact hl c d (L+leftLabelIncrement ab.1 ab.2) i
    · change (((nodeAddress (skeletonCell r).1 i).foldl (fun state b => state.bind (fun z =>
        (nextState c b z.1).map (fun r => (r.1,z.2+r.2))))
          (some (.finite (restore r),L+rightLabelIncrement ab.1 ab.2))).map Prod.snd)=_
      exact hr c d (L+rightLabelIncrement ab.1 ab.2) i

/-- The actual Code incomingLabel, with exactly its original root-zero gauge. -/
theorem restored_incomingLabel (q : CroppedTree) (v : Vertex (.inl (skeletonCell q))) :
    incomingLabel (.inl (restoredCell q)) (restoreGeometricVertex q v)=
      incomingLabel (.inl (skeletonCell q)) v := by
  obtain ⟨i,rfl⟩ := (vertexIndexEquiv (skeletonCell q)).surjective v
  cases i with
  | inl i =>
    change incomingLabel (.inl (restoredCell q))
      (restoreGeometricVertex q (rootVertex _))=incomingLabel _ (rootVertex _)
    rw [restoreGeometricVertex_root]
    rfl
  | inr i =>
    have ha := (restoreGeometricVertex_val q (vertexIndexEquiv (skeletonCell q) (Sum.inr i))).trans
      (actual_vertexIndex_val (skeletonCell q) (Sum.inr i))
    have hb := actual_vertexIndex_val (skeletonCell q) (Sum.inr i)
    have hr : decode (restoredCell q).1 (restoredCell q).2=restore q := decode_pack _
    have hs : decode (skeletonCell q).1 (skeletonCell q).2=skeleton q := decode_pack _
    unfold incomingLabel
    rw [ha,hb]
    simp only [vertexAddress,Sum.elim_inr,Option.bind_some]
    exact congrArg (fun z : Option ℝ => z.getD 0) (by
      simpa only [trace,initialState,hr,hs] using
        restore_label_fold q (.inl (restoredCell q)) (.inl (skeletonCell q)) 0 i)

theorem castFiniteVertex_incomingLabel {s t : FiniteTree} (h : s=t) (v : Vertex (.inl s)) :
    incomingLabel (.inl t) (castFiniteVertex h v)=incomingLabel (.inl s) v := by
  cases h
  rfl

/-- Every physical patch vertex AND boundary stub retains its actual
original inherited label; the complete child remains stored beyond it. -/
theorem originalVertex_incomingLabel (T : AngleTree) (v : Vertex (.inl (skeletonCell (crop T)))) :
    incomingLabel (.inl (packAngleTree T)) (originalVertex T v)=
      incomingLabel (.inl (skeletonCell (crop T))) v :=
  (castFiniteVertex_incomingLabel (restored_crop_cell T) _).trans (restored_incomingLabel (crop T) v)

end WP.V5.Brownian.BC.RecordRootSupport
