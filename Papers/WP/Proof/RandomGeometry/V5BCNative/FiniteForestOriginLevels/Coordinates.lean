import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGeometry.LocalData
import Papers.WP.Proof.RandomGeometry.V5BCNative.CutMidpointProposal.PhysicalSide

/-! Actual child incoming sides pulled through the existing COMPLETE finite
forest diagram. Only the literal cyclic port map and SAME positive lambda
gauge are used; no physical height, geometry or wanted law is a premise. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteForestOriginLevels
open Common VertexRoot FiniteAnySidePriorProposal FiniteUniformRootMark
open FiniteForestGeometry CutMidpointProposal OriginLevelDictionary
open WP.V5.Brownian.BC.Geometry CyclicReroot

def originalChildVertex (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (j : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 j))) :
    Vertex (.inl (forgetMark q)) := e.symm (Sum.inr ⟨j,v⟩)

def originalChildSide (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3)
    (j : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 j))) : Fin 3 :=
  (portRotation (r (originalChildVertex q d e j v))).symm 0

lemma actual_child_side_rotation (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3)
    (j : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 j))) :
    turnSide (r (originalChildVertex q d e j v)) (originalChildSide q d e r j v)=0 := by
  rw [←portRotation_apply]
  exact (portRotation _).apply_symm_apply 0

lemma actual_vertex_incoming_lambda (c : Code) (v : Vertex c) :
    vertexLambdas c v 0=incomingLambda c v := by
  cases he : vertexAngles c v <;> simp [vertexLambdas,he]

lemma actual_original_child_lambda (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3) (gauge : ℝ) (hg : 0<gauge)
    (hLambda : ∀ v k,forestLambda d (e v) (turnSide (r v) k)=
      gauge*vertexLambdas (.inl (forgetMark q)) v k)
    (j : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 j))) :
    vertexLambdas (.inl (forgetMark q)) (originalChildVertex q d e j v)
      (originalChildSide q d e r j v)=
      incomingLambda (patchCode (finiteGraftedData d)) (blackStub (finiteGraftedData d) j)*
        incomingLambda (.inl (d.2.2 j)) v.val/gauge := by
  have h := hLambda (originalChildVertex q d e j v) (originalChildSide q d e r j v)
  rw [actual_child_side_rotation] at h
  have he : e (originalChildVertex q d e j v)=Sum.inr ⟨j,v⟩ := e.apply_symm_apply _
  rw [he] at h
  change incomingLambda (patchCode (finiteGraftedData d)) (blackStub (finiteGraftedData d) j)*
    vertexLambdas (.inl (d.2.2 j)) v.val 0=_ at h
  rw [actual_vertex_incoming_lambda] at h
  apply (eq_div_iff (ne_of_gt hg)).mpr
  nlinarith [h]

lemma actual_first_child_label (d : FiniteForestSeed) (j : BlackPort d.1) :
    incomingLabel (.inl (d.2.2 j)) (firstChildVertex (finiteGraftedData d) j).val=0 := by
  simp [firstChildVertex,incomingLabel,addressVertex,trace]

end WP.V5.Brownian.BC.FiniteForestOriginLevels
