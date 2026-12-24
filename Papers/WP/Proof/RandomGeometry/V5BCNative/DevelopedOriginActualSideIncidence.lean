import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.SpinePath
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningLeafDevelopedHorocycles

/-! The original tree and folded attachments exhaust every side of every actual tile. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry OpeningHead

private theorem actual_trace_step (t : FiniteTree) (p : List Bool) (b : Bool) :
    trace (.inl t) (p++[b]) = (trace (.inl t) p).bind
      (fun q => (nextState (.inl t) b q.1).map (fun r => (r.1,q.2+r.2))) :=
  FirstCut.trace_append_one _ _ _

/-- Every actual atlas side is either an original parent-child pairing or
one of the two actual vertical sides of a folded leaf. -/
theorem actual_finiteAtlas_side_incidence (t : FiniteTree) (v : Vertex (.inl t)) (j : Fin 3) :
    (∃ w k, AdjacentSides (.inl t) v j w k) ∨
      (∃ w k, AdjacentSides (.inl t) w k v j) ∨ (IsLeaf (.inl t) v ∧ j ≠ 0) := by
  by_cases hj : j = 0
  · subst j
    cases hv : v.val with
    | none =>
        exact Or.inl ⟨oldOpeningAdjacentVertex t,0,rfl,[],rfl,Or.inl ⟨rfl,hv,rfl⟩⟩
    | some p =>
        refine Or.inr (Or.inl ?_)
        induction p using List.reverseRecOn with
        | nil =>
            exact ⟨rootVertex _,0,rfl,[],hv,Or.inl ⟨rfl,rfl,rfl⟩⟩
        | append_singleton p b _ =>
            have ht := v.property
            rw [hv] at ht
            have h := show (trace (.inl t) (p++[b])).isSome = true from ht
            rw [actual_trace_step] at h
            have hP : ValidAddress (.inl t) p := by
              cases he : trace (.inl t) p with
              | none => simp [he] at h
              | some q => simp [ValidAddress,he]
            exact ⟨addressVertex _ p hP,if b then 2 else 1,rfl,p++[b],hv,
              Or.inr ⟨p,b,rfl,rfl,rfl⟩⟩
  · by_cases hleaf : IsLeaf (.inl t) v
    · exact Or.inr (Or.inr ⟨hleaf,hj⟩)
    · refine Or.inl ?_
      let b : Bool := j = 2
      have he : j = (if b then 2 else 1) := by fin_cases j <;> simp_all [b]
      cases hv : v.val with
      | none => simp [IsLeaf,vertexAngles,hv] at hleaf
      | some p =>
          have hP : ValidAddress (.inl t) (p++[b]) := by
            unfold ValidAddress
            rw [actual_trace_step]
            cases ht : trace (.inl t) p with
            | none => simp [IsLeaf,vertexAngles,hv,ht] at hleaf
            | some q =>
                rcases q with ⟨s,l⟩
                cases s with
                | spine n => simp [IsLeaf,vertexAngles,hv,ht,nodeAngles] at hleaf
                | finite s =>
                    cases s with
                    | nil => simp [IsLeaf,vertexAngles,hv,ht,nodeAngles] at hleaf
                    | node a l r => cases hB : b <;> simp [nextState]
          exact ⟨addressVertex _ (p++[b]) hP,0,rfl,p++[b],rfl,Or.inr ⟨p,b,rfl,hv,he⟩⟩

/-- Once the original tree has a cubic, no ordinary seam joins two leaf tiles.
The sole possible leaf parent at such a seam is the distinguished root leaf. -/
theorem actual_finiteAtlas_ordinary_side_has_cubic (t : FiniteTree) (hN : 2 ≤ t.1.numLeaves)
    (v w : Vertex (.inl t)) (j k : Fin 3) (hSide : AdjacentSides (.inl t) v j w k) :
    (vertexAngles (.inl t) v).isSome ∨ (vertexAngles (.inl t) w).isSome := by
  obtain ⟨_,p,hwp,hr | ⟨a,b,rfl,hva,_⟩⟩ := hSide
  · apply Or.inr
    have hw : w = oldOpeningAdjacentVertex t := by
      apply Subtype.ext
      change w.val = some []
      rw [hwp,hr.1]
    rw [hw,old_opening_adjacent_vertex_angles t hN]
    rfl
  · apply Or.inl
    have hp := w.property
    rw [hwp] at hp
    change (trace (.inl t) (a++[b])).isSome = true at hp
    rw [actual_trace_step] at hp
    cases ht : trace (.inl t) a with
    | none => simp [ht] at hp
    | some q =>
        rcases q with ⟨s,l⟩
        cases s with
        | spine n => simp [ht,nextState] at hp
        | finite s =>
            cases s with
            | nil => simp [ht,nextState] at hp
            | node a l r => simp [vertexAngles,hva,ht,nodeAngles]

end WP.V5.Brownian.BC
