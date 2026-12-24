import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestPatchRotationLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCutEndpointAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestFinalGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestRerootCoordinates

/-! The angular change of the patch slot preserves the actual finite
forest's original interior and child pieces and the angles on their ports. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry

theorem successorInteriorEmbedding (p : PatchShape) (i : InteriorIndex p) :
    interiorEmbedding (successorPatch p) (successorInteriorIndex p i) =
      successorVertexIndexEquiv p.shape (interiorEmbedding p i) := by
  cases i with
  | inl i => exact (successorVertexIndex_cubic p.shape i).symm
  | inr i =>
    rcases p with ⟨s,red⟩
    cases red with
    | none => exact Empty.elim i
    | some k =>
      cases i
      exact (successorVertexIndex_leaf s k).symm

private theorem successorBlackStub (d : FiniteForestSeed) (i : BlackPort d.1) :
    blackStub (finiteGraftedData (successorFiniteForest d)) (successorBlackPortEquiv d.1 i) =
      successorGeometricVertexEquiv ⟨d.1.shape,d.2.1.1⟩ (blackStub (finiteGraftedData d) i) := by
  let t : FiniteTree := ⟨d.1.shape,d.2.1.1⟩
  change vertexIndexEquiv (successorFiniteTree t) (vertexPartitionEquiv (successorShape t.1)
      (.inr (successorLeafEquiv t.1 i.val))) =
    successorGeometricVertexEquiv t (vertexIndexEquiv t (vertexPartitionEquiv t.1 (.inr i.val)))
  rw [successorGeometricVertex_indexed,successorVertexIndex_leaf]

private theorem successorPatchVertex (d : FiniteForestSeed) (i : InteriorIndex d.1) :
    patchVertex (finiteGraftedData (successorFiniteForest d)) (successorInteriorIndex d.1 i) =
      successorGeometricVertexEquiv ⟨d.1.shape,d.2.1.1⟩ (patchVertex (finiteGraftedData d) i) := by
  change vertexIndexEquiv (successorFiniteTree ⟨d.1.shape,d.2.1.1⟩)
      (interiorEmbedding (successorPatch d.1) (successorInteriorIndex d.1 i)) = _
  rw [successorInteriorEmbedding]
  exact (successorGeometricVertex_indexed _ _).symm

def castRealChildVertex {a b : Code} (h : a = b) : RealChildVertex a ≃ RealChildVertex b :=
  Equiv.cast (congrArg RealChildVertex h)

theorem castRealChildVertex_paired {a b : Code} (h : a = b)
    (v w : RealChildVertex a) (j k : Fin 3) :
    Paired b (castRealChildVertex h v).val j (castRealChildVertex h w).val k ↔
      Paired a v.val j w.val k := by
  cases h
  rfl

theorem castRealChildVertex_angles {a b : Code} (h : a = b)
    (v : RealChildVertex a) :
    vertexAngles b (castRealChildVertex h v).val = vertexAngles a v.val := by
  cases h
  rfl

private theorem castRealChildVertex_first (g g' : GraftedData) (p : BlackPort g.patch)
    (p' : BlackPort g'.patch) (h : g.children p = g'.children p') :
    castRealChildVertex h (firstChildVertex g p) = firstChildVertex g' p' := by
  let first (c : Code) : RealChildVertex c :=
    ⟨addressVertex c [] (by trivial),by intro hh; cases hh⟩
  change castRealChildVertex h (first (g.children p)) = first (g'.children p')
  generalize g.children p = a at h ⊢
  generalize g'.children p' = b at h ⊢
  cases h
  rfl

theorem successorChild_code (d : FiniteForestSeed) (i : BlackPort d.1) :
    (finiteGraftedData d).children i =
      (finiteGraftedData (successorFiniteForest d)).children (successorBlackPortEquiv d.1 i) :=
  congrArg finiteChildCode (successorForestChildren_apply d.1 d.2.2 i).symm

set_option maxHeartbeats 1200000 in
-- The transported child equivalence elaborates over two dependent port fibres.
def successorForestVertex (d : FiniteForestSeed) :
    GraftVertex (finiteGraftedData d) ≃ GraftVertex (finiteGraftedData (successorFiniteForest d)) := by
  let g := finiteGraftedData d
  let g' := finiteGraftedData (successorFiniteForest d)
  let child := Equiv.sigmaCongr (β₁ := fun i : BlackPort d.1 => RealChildVertex (g.children i))
    (β₂ := fun j : BlackPort (successorPatch d.1) => RealChildVertex (g'.children j))
    (successorBlackPortEquiv d.1) (fun i => castRealChildVertex (successorChild_code d i))
  exact Equiv.sumCongr (successorInteriorIndex d.1) child

theorem successorForestVertex_inl (d : FiniteForestSeed) (i : InteriorIndex d.1) :
    successorForestVertex d (.inl i) = .inl (successorInteriorIndex d.1 i) := rfl

set_option maxHeartbeats 650000 in
-- Reduce the finite graft to its two dependent child-fibre projections.
theorem successorForestVertex_inr (d : FiniteForestSeed) (p : BlackPort d.1)
    (v : RealChildVertex ((finiteGraftedData d).children p)) :
    successorForestVertex d (.inr ⟨p,v⟩) =
      .inr ⟨successorBlackPortEquiv d.1 p,castRealChildVertex (successorChild_code d p) v⟩ := rfl

theorem successorForest_firstChild (d : FiniteForestSeed) (p : BlackPort d.1) :
    castRealChildVertex (successorChild_code d p) (firstChildVertex (finiteGraftedData d) p) =
      firstChildVertex (finiteGraftedData (successorFiniteForest d)) (successorBlackPortEquiv d.1 p) :=
  castRealChildVertex_first (finiteGraftedData d) (finiteGraftedData (successorFiniteForest d))
    p (successorBlackPortEquiv d.1 p) (successorChild_code d p)

def successorForestPort (d : FiniteForestSeed) (v : GraftVertex (finiteGraftedData d)) :
    Equiv.Perm (Fin 3) :=
  Sum.elim (fun i => successorPortEquiv d.1.shape (interiorEmbedding d.1 i)) (fun _ => Equiv.refl _) v

theorem successorForestPort_add_one (d : FiniteForestSeed) (v : GraftVertex (finiteGraftedData d))
    (j : Fin 3) : successorForestPort d v (j + 1) = successorForestPort d v j + 1 := by
  cases v with
  | inl i => exact successorPort_add_one _ _ j
  | inr q => rfl

theorem successorForest_patchPair (d : FiniteForestSeed)
    (i l : InteriorIndex d.1) (j k : Fin 3) :
    Paired (patchCode (finiteGraftedData (successorFiniteForest d)))
      (patchVertex (finiteGraftedData (successorFiniteForest d)) (successorInteriorIndex d.1 i))
      (successorForestPort d (.inl i) j)
      (patchVertex (finiteGraftedData (successorFiniteForest d)) (successorInteriorIndex d.1 l))
      (successorForestPort d (.inl l) k) ↔
    Paired (patchCode (finiteGraftedData d)) (patchVertex (finiteGraftedData d) i) j
      (patchVertex (finiteGraftedData d) l) k := by
  let T : FiniteTree := ⟨d.1.shape,d.2.1.1⟩
  let I := vertexIndexEquiv T
  rw [successorPatchVertex,successorPatchVertex]
  have h := actual_successor_Paired T (I (interiorEmbedding d.1 i)) j
    (I (interiorEmbedding d.1 l)) k
  simp only [I,Equiv.symm_apply_apply] at h
  exact h

theorem successorForest_seamPair (d : FiniteForestSeed)
    (i : InteriorIndex d.1) (p : BlackPort d.1) (j : Fin 3) :
    Paired (patchCode (finiteGraftedData (successorFiniteForest d)))
      (patchVertex (finiteGraftedData (successorFiniteForest d)) (successorInteriorIndex d.1 i))
      (successorForestPort d (.inl i) j)
      (blackStub (finiteGraftedData (successorFiniteForest d)) (successorBlackPortEquiv d.1 p)) 0 ↔
    Paired (patchCode (finiteGraftedData d)) (patchVertex (finiteGraftedData d) i) j
      (blackStub (finiteGraftedData d) p) 0 := by
  let T : FiniteTree := ⟨d.1.shape,d.2.1.1⟩
  let I := vertexIndexEquiv T
  rw [successorPatchVertex,successorBlackStub]
  have h := actual_successor_Paired T (I (interiorEmbedding d.1 i)) j
    (I (vertexPartitionEquiv d.1.shape (.inr p.val))) 0
  simp only [I,Equiv.symm_apply_apply] at h
  have hP : successorPortEquiv d.1.shape (vertexPartitionEquiv d.1.shape (.inr p.val)) 0 = 0 := by
    simp only [successorPortEquiv,vertexOnReversedPath,Equiv.symm_apply_apply,
      Sum.elim_inr,Bool.false_eq_true,ite_false,Equiv.refl_apply]
  rw [hP] at h
  exact h

end WP.V5.Brownian.BC.FiniteForestCoding
