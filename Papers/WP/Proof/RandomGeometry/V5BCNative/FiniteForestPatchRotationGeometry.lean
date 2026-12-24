import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestPatchSlotTransport

/-! The actual patch-slot transport preserves every original sewn edge and
the opposite angle at each original physical port. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry

set_option maxHeartbeats 1400000 in
-- The four original edge clauses carry dependent child indices.
/-- The cyclic change of chart carries every actual original patch edge,
every original child edge, and both orientations of each true graft seam. -/
theorem successorForestPaired (d : FiniteForestSeed) (v w : GraftVertex (finiteGraftedData d))
    (j k : Fin 3) :
    forestPaired (successorFiniteForest d) (successorForestVertex d v) (successorForestPort d v j)
      (successorForestVertex d w) (successorForestPort d w k) ↔ forestPaired d v j w k := by
  constructor
  · intro h
    rcases h with ⟨i,l,hi,hl,hPair⟩ | ⟨p,a,b,ha,hb,hPair⟩ |
      ⟨p,i,hi,hp,h0,hPair⟩ | ⟨p,i,hi,hp,h0,hPair⟩
    · obtain ⟨i,rfl⟩ := (successorInteriorIndex d.1).surjective i
      obtain ⟨l,rfl⟩ := (successorInteriorIndex d.1).surjective l
      rw [← successorForestVertex_inl d i] at hi
      rw [← successorForestVertex_inl d l] at hl
      have hv := (successorForestVertex d).injective hi
      have hw := (successorForestVertex d).injective hl
      subst v w
      exact Or.inl ⟨i,l,rfl,rfl,(successorForest_patchPair d i l j k).mp hPair⟩
    · obtain ⟨p,rfl⟩ := (successorBlackPortEquiv d.1).surjective p
      obtain ⟨a,rfl⟩ := (castRealChildVertex (successorChild_code d p)).surjective a
      obtain ⟨b,rfl⟩ := (castRealChildVertex (successorChild_code d p)).surjective b
      rw [← successorForestVertex_inr d p a] at ha
      rw [← successorForestVertex_inr d p b] at hb
      have hv := (successorForestVertex d).injective ha
      have hw := (successorForestVertex d).injective hb
      subst v w
      exact Or.inr (Or.inl ⟨p,a,b,rfl,rfl,
        (castRealChildVertex_paired (successorChild_code d p) a b j k).mp hPair⟩)
    · obtain ⟨p,rfl⟩ := (successorBlackPortEquiv d.1).surjective p
      obtain ⟨i,rfl⟩ := (successorInteriorIndex d.1).surjective i
      rw [← successorForest_firstChild d p,
        ← successorForestVertex_inr d p (firstChildVertex (finiteGraftedData d) p)] at hp
      rw [← successorForestVertex_inl d i] at hi
      have hv := (successorForestVertex d).injective hi
      have hw := (successorForestVertex d).injective hp
      subst v w
      exact Or.inr (Or.inr (Or.inl ⟨p,i,rfl,rfl,h0,(successorForest_seamPair d i p j).mp hPair⟩))
    · obtain ⟨p,rfl⟩ := (successorBlackPortEquiv d.1).surjective p
      obtain ⟨i,rfl⟩ := (successorInteriorIndex d.1).surjective i
      rw [← successorForest_firstChild d p,
        ← successorForestVertex_inr d p (firstChildVertex (finiteGraftedData d) p)] at hp
      rw [← successorForestVertex_inl d i] at hi
      have hw := (successorForestVertex d).injective hi
      have hv := (successorForestVertex d).injective hp
      subst v w
      exact Or.inr (Or.inr (Or.inr ⟨p,i,rfl,rfl,h0,(successorForest_seamPair d i p k).mp hPair⟩))
  · intro h
    rcases h with ⟨i,l,rfl,rfl,hPair⟩ | ⟨p,a,b,rfl,rfl,hPair⟩ |
      ⟨p,i,rfl,rfl,rfl,hPair⟩ | ⟨p,i,rfl,rfl,rfl,hPair⟩
    · exact Or.inl ⟨successorInteriorIndex d.1 i,successorInteriorIndex d.1 l,
        successorForestVertex_inl d i,successorForestVertex_inl d l,
        (successorForest_patchPair d i l j k).mpr hPair⟩
    · exact Or.inr (Or.inl ⟨successorBlackPortEquiv d.1 p,
        castRealChildVertex (successorChild_code d p) a,
        castRealChildVertex (successorChild_code d p) b,
        successorForestVertex_inr d p a,successorForestVertex_inr d p b,
        (castRealChildVertex_paired (successorChild_code d p) a b j k).mpr hPair⟩)
    · apply Or.inr; apply Or.inr; apply Or.inl
      refine ⟨successorBlackPortEquiv d.1 p,successorInteriorIndex d.1 i,
        successorForestVertex_inl d i,?_,rfl,(successorForest_seamPair d i p j).mpr hPair⟩
      rw [successorForestVertex_inr,successorForest_firstChild]
    · apply Or.inr; apply Or.inr; apply Or.inr
      refine ⟨successorBlackPortEquiv d.1 p,successorInteriorIndex d.1 i,
        successorForestVertex_inl d i,?_,rfl,(successorForest_seamPair d i p k).mpr hPair⟩
      rw [successorForestVertex_inr,successorForest_firstChild]

private theorem forestChildAngles (d : FiniteForestSeed) (p : BlackPort d.1)
    (v : RealChildVertex ((finiteGraftedData d).children p)) :
    forestVertexAngles d (.inr ⟨p,v⟩) = vertexAngles ((finiteGraftedData d).children p) v.val := rfl

private theorem forestChildLeaf (d : FiniteForestSeed) (p : BlackPort d.1)
    (v : RealChildVertex ((finiteGraftedData d).children p)) :
    forestLeaf d (.inr ⟨p,v⟩) ↔ forestVertexAngles d (.inr ⟨p,v⟩) = none := Iff.rfl

set_option maxHeartbeats 1200000 in
-- The child slot remains the original complete code after the dependent port cast.
private theorem successorForest_childVertexAngles (d : FiniteForestSeed) (p : BlackPort d.1)
    (v : RealChildVertex ((finiteGraftedData d).children p)) :
    forestVertexAngles (successorFiniteForest d)
      (.inr ⟨successorBlackPortEquiv d.1 p,castRealChildVertex (successorChild_code d p) v⟩) =
      forestVertexAngles d (.inr ⟨p,v⟩) := by
  exact (forestChildAngles (successorFiniteForest d) (successorBlackPortEquiv d.1 p)
    (castRealChildVertex (successorChild_code d p) v)).trans
      ((castRealChildVertex_angles (successorChild_code d p) v).trans
        (forestChildAngles d p v).symm)

def forestOpposite (d : FiniteForestSeed) (v : GraftVertex (finiteGraftedData d))
    (j : Fin 3) : ℝ :=
  (forestVertexAngles d v).elim 0 (fun ab => triangleOpposite ab j)

set_option maxHeartbeats 800000 in
-- Unfold the dependent patch and child vertex readouts in each angle clause.
theorem successorForestOpposite (d : FiniteForestSeed) (v : GraftVertex (finiteGraftedData d))
    (j : Fin 3) :
    forestOpposite (successorFiniteForest d) (successorForestVertex d v)
      (successorForestPort d v j) = forestOpposite d v j := by
  cases v with
  | inl v =>
    rw [successorForestVertex_inl]
    let t : FiniteTree := ⟨d.1.shape,d.2.1.1⟩
    have h := successorVertex_indexedOpposite t.1 t.2 (interiorEmbedding d.1 v) j
    change vertexOpposite (successorFiniteTree t).1 (successorFiniteTree t).2 _ _ =
      vertexOpposite t.1 t.2 _ _ at h
    rw [vertexOpposite_actual (successorFiniteTree t),vertexOpposite_actual t,
      ← successorInteriorEmbedding] at h
    exact h
  | inr q =>
    obtain ⟨p,v⟩ := q
    rw [successorForestVertex_inr]
    simp only [forestOpposite,successorForestPort,Sum.elim_inr,Equiv.refl_apply,
      successorForest_childVertexAngles]

set_option maxHeartbeats 800000 in
-- The child case compares the leaves in equal finite-child codes.
theorem successorForestLeaf (d : FiniteForestSeed) (v : GraftVertex (finiteGraftedData d)) :
    forestLeaf (successorFiniteForest d) (successorForestVertex d v) ↔ forestLeaf d v := by
  cases v with
  | inl v =>
    rw [successorForestVertex_inl]
    let t : FiniteTree := ⟨d.1.shape,d.2.1.1⟩
    change InteriorIndex d.1 at v
    rcases v with v | v
    · let v' := successorCubicEquiv t.1 v
      change (vertexAngles (.inl (successorFiniteTree t))
        (vertexIndexEquiv (successorFiniteTree t)
          (vertexPartitionEquiv (successorFiniteTree t).1 (.inl v'))) = none) ↔
        vertexAngles (.inl t) (vertexIndexEquiv t (vertexPartitionEquiv t.1 (.inl v))) = none
      rw [actual_vertexAngles_cubic,actual_vertexAngles_cubic]
      simp
    · rcases d with ⟨⟨s,red⟩,x,child⟩
      cases red with
      | none => exact Empty.elim v
      | some r =>
        cases v
        exact iff_of_true
          (actual_vertexAngles_leaf (successorFiniteTree t) (successorLeafEquiv s r))
          (actual_vertexAngles_leaf t r)
  | inr q =>
    obtain ⟨p,v⟩ := q
    rw [successorForestVertex_inr]
    rw [forestChildLeaf,forestChildLeaf,successorForest_childVertexAngles]

theorem fullForest_indexedOpposite (d : FiniteForestSeed) (v : VertexIndex (fullForestTree d).1)
    (j : Fin 3) :
    let w := vertexIndexEquiv (fullForestTree d) v
    forestOpposite d (fullForestVertexEquiv d w) (turnSide (fullForestRotation d w) j) =
      vertexOpposite (fullForestTree d).1 (fullForestTree d).2 v j := by
  let w := vertexIndexEquiv (fullForestTree d) v
  change forestOpposite d (fullForestVertexEquiv d w) (turnSide (fullForestRotation d w) j) = _
  rw [vertexOpposite_actual]
  change _ = (vertexAngles (.inl (fullForestTree d)) w).elim 0 _
  rw [fullForestAngles]
  cases h : forestVertexAngles d (fullForestVertexEquiv d w) with
  | none =>
    change (forestVertexAngles d (fullForestVertexEquiv d w)).elim 0 _ = _
    rw [h]
    rfl
  | some ab =>
    change (forestVertexAngles d (fullForestVertexEquiv d w)).elim 0 _ = _
    rw [h]
    cases hr : fullForestRotated d w
    · simp [fullForestRotation,hr,turnSide]
    · simp only [fullForestRotation,hr,ite_true,Option.map_some,Option.elim_some]
      have hJ : (finRotate 3).symm (turnSide 2 j) = j := by fin_cases j <;> decide
      simpa only [hJ] using (triangleOpposite_rotate ab (turnSide 2 j)).symm

end WP.V5.Brownian.BC.FiniteForestCoding
