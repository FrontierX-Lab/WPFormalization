import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Connectivity
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningDevelopedRegions
import Papers.WP.Proof.RandomGeometry.V5BCNative.PairedSideHeight.Neighbours

/-! Every actual side has its original partner, including restored black
attachments and the vertical folds on true leaf triangles. -/
noncomputable section
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot DecorationPath CyclicReroot RootForestEdges RootForestGeometry
open WP.V5.Brownian.BC.Geometry OpeningHead SideDevelopment

private theorem code_incoming_paired (c : Code) (v : Vertex c) :
    ∃ w : Vertex c, ∃ k : Fin 3, Paired c v 0 w k := by
  rcases v with ⟨p,hp⟩
  cases p with
  | none =>
    exact ⟨addressVertex c [] (by trivial),0,
      Or.inl ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩⟩
  | some p =>
    induction p using List.reverseRecOn with
    | nil =>
      exact ⟨rootVertex c,0,Or.inr ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩⟩
    | append_singleton p b _ =>
      have hPre := validAddress_of_snoc hp
      exact ⟨addressVertex c p hPre,childSide b,
        Or.inr ⟨rfl,p ++ [b],rfl,Or.inr ⟨p,b,rfl,rfl,rfl⟩⟩⟩

private theorem code_cubic_outgoing_paired (c : Code) (v : Vertex c) (hV : ¬IsLeaf c v)
    (b : Bool) : ∃ w : Vertex c, Paired c v (childSide b) w 0 := by
  rcases v with ⟨p,hp⟩
  cases p with
  | none => exact (hV rfl).elim
  | some p =>
    have hNext : ValidAddress c (p ++ [b]) := by
      rw [ValidAddress,FirstCut.trace_append_one]
      cases ht : trace c p with
      | none => simp [IsLeaf,vertexAngles,ht] at hV
      | some s =>
        obtain ⟨s,l⟩ := s
        cases s with
        | finite a =>
          cases a with
          | nil => simp [IsLeaf,vertexAngles,ht,nodeAngles] at hV
          | node ab l r =>
            cases b <;> simp [nextState]
        | spine i =>
          cases c with
          | inl t => simp [IsLeaf,vertexAngles,ht,nodeAngles] at hV
          | inr w => simp [nextState]; split <;> rfl
    exact ⟨addressVertex c (p ++ [b]) hNext,Or.inl
      ⟨rfl,p ++ [b],rfl,Or.inr ⟨p,b,rfl,rfl,rfl⟩⟩⟩

private theorem code_leaf_paired_side_zero (c : Code) {v w : Vertex c} {j k : Fin 3}
    (hV : IsLeaf c v) (h : Paired c v j w k) : j = 0 := by
  rcases h with h | h
  · obtain ⟨_,a,ha,hRoot | hNext⟩ := h
    · exact hRoot.2.2
    · obtain ⟨q,b,rfl,hq,_⟩ := hNext
      have hAddress : ValidAddress c q := by simpa only [hq] using v.property
      have hProof : v = addressVertex c q hAddress := Subtype.ext hq
      have hChild : ValidAddress c (q ++ [b]) := by simpa only [ha] using w.property
      exact (no_extension_of_terminal hAddress (hProof ▸ hV) [b] (by simp) hChild).elim
  · exact h.1

/-- Only the original side zero of a physical leaf is paired to another
triangle. Its two vertical sides are folded within the same piece. -/
theorem graftLeaf_paired_side_zero (g : GraftedData) {v w : GraftVertex g} {j k : Fin 3}
    (hv : graftLeaf g v) (h : graftPaired g v j w k) : j = 0 := by
  rcases h with ⟨i,l,rfl,rfl,h⟩ | ⟨p,a,b,rfl,rfl,h⟩ |
    ⟨p,i,rfl,rfl,_,h⟩ | ⟨p,i,rfl,rfl,hj,_⟩
  · exact code_leaf_paired_side_zero (patchCode g) hv h
  · exact code_leaf_paired_side_zero (g.children p) hv h
  · exact code_leaf_paired_side_zero (patchCode g) hv h
  · exact hj

private theorem code_side_paired_or_fold (c : Code) (v : Vertex c) (j : Fin 3) :
    (∃ w : Vertex c, ∃ k : Fin 3, Paired c v j w k) ∨ (IsLeaf c v ∧ j ≠ 0) := by
  classical
  fin_cases j
  · exact Or.inl (code_incoming_paired c v)
  · by_cases h : IsLeaf c v
    · exact Or.inr ⟨h,by decide⟩
    · obtain ⟨w,hw⟩ := code_cubic_outgoing_paired c v h false
      exact Or.inl ⟨w,0,hw⟩
  · by_cases h : IsLeaf c v
    · exact Or.inr ⟨h,by decide⟩
    · obtain ⟨w,hw⟩ := code_cubic_outgoing_paired c v h true
      exact Or.inl ⟨w,0,hw⟩

private theorem patch_real_or_stub (g : GraftedData) (v : Vertex (patchCode g)) :
    (∃ i : InteriorIndex g.patch, patchVertex g i = v) ∨
      ∃ p : BlackPort g.patch, blackStub g p = v := by
  classical
  let t : FiniteTree := ⟨g.patch.shape,g.angles⟩
  obtain ⟨n,rfl⟩ := (vertexIndexEquiv t).surjective v
  obtain ⟨n,rfl⟩ := (vertexPartitionEquiv g.patch.shape).surjective n
  rcases n with n | n
  · exact Or.inl ⟨.inl n,rfl⟩
  · by_cases hn : g.patch.redLeaf = some n
    · have hUnit : RedPiece g.patch := by simpa [RedPiece,hn] using ()
      refine Or.inl ⟨.inr hUnit,?_⟩
      change vertexIndexEquiv t (vertexPartitionEquiv g.patch.shape
        (.inr (redPieceLeaf g.patch hUnit))) = _
      simp only [redPieceLeaf,hn,Option.getD_some]
    · exact Or.inr ⟨⟨n,hn⟩,rfl⟩

/-- The real graft has a genuine partner for all three sides of each triangle.
A nonzero side of a true leaf uses the original vertical fold. -/
theorem graftSide_paired_or_fold (g : GraftedData) (v : GraftVertex g) (j : Fin 3) :
    (∃ w : GraftVertex g, ∃ k : Fin 3, graftPaired g v j w k) ∨
      (graftLeaf g v ∧ j ≠ 0) := by
  rcases v with i | ⟨p,v⟩
  · rcases code_side_paired_or_fold (patchCode g) (patchVertex g i) j with
      ⟨u,k,hu⟩ | h
    · rcases patch_real_or_stub g u with ⟨l,rfl⟩ | ⟨q,rfl⟩
      · exact Or.inl ⟨.inl l,k,Or.inl ⟨i,l,rfl,rfl,hu⟩⟩
      · have hLeaf : IsLeaf (patchCode g) (blackStub g q) :=
          actual_vertexAngles_leaf ⟨g.patch.shape,g.angles⟩ q.val
        have hk := code_leaf_paired_side_zero (patchCode g) hLeaf hu.symm
        exact Or.inl ⟨.inr ⟨q,firstChildVertex g q⟩,k,
          Or.inr (Or.inr (Or.inl ⟨q,i,rfl,rfl,hk,hk ▸ hu⟩))⟩
    · exact Or.inr h
  · rcases code_side_paired_or_fold (g.children p) v.val j with ⟨u,k,hu⟩ | h
    · by_cases hReal : u.val ≠ none
      · let w : RealChildVertex (g.children p) := ⟨u,hReal⟩
        exact Or.inl ⟨.inr ⟨p,w⟩,k,Or.inr (Or.inl ⟨p,v,w,rfl,rfl,hu⟩)⟩
      · have hNone : u.val = none := not_ne_iff.mp hReal
        have hj : j = 0 := by
          rcases hu with hu | hu
          · obtain ⟨_,a,ha,_⟩ := hu
            rw [hNone] at ha
            cases ha
          · exact hu.1
        have hv : v = firstChildVertex g p :=
          Subtype.ext (Subtype.ext (PairedSideHeight.paired_to_none _ _ _ _ _ hNone hu))
        let hp := mark_associatedCount_pos g.patch g.mark
        let i := portInterior g.patch hp p
        exact Or.inl ⟨.inl i,portSide g.patch p,
          Or.inr (Or.inr (Or.inr ⟨p,i,rfl,congrArg (fun z : RealChildVertex (g.children p) =>
            (Sum.inr ⟨p,z⟩ : GraftVertex g)) hv,hj,portInterior_paired g hp p⟩))⟩
    · exact Or.inr h

end WP.V5.Brownian.BC.GraftDeterministic
