import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginLevelDictionary.Levels

/-! The actual PHYSICAL level of any fixed triangle side, with the SAME
finite total-origin gauge. Only side0 is an incoming-label level. -/
noncomputable section
namespace WP.V5.Brownian.BC.CutMidpointProposal
open Common OriginCactusProposal
open WP.V5.Brownian.BC.Geometry

def physicalSideLevel (t : FiniteTree) (R : FiniteRealization t)
    (v : Vertex (.inl t)) (j : Fin 3) : ℝ :=
  letI := R.verticesFinite
  letI := Fintype.ofFinite (Vertex (.inl t))
  Real.log (finiteOriginScale t*vertexLambdas (.inl t) v j/Real.sqrt 2)

lemma actual_incoming_side_level (t : FiniteTree) (R : FiniteRealization t)
    (v : Vertex (.inl t)) : physicalSideLevel t R v 0=finitePhysicalEdgeLevel t R v := by
  let _ := R.verticesFinite
  let _ := Fintype.ofFinite (Vertex (.inl t))
  have h0 : vertexLambdas (.inl t) v 0=incomingLambda (.inl t) v := by
    cases he : vertexAngles (.inl t) v <;> simp [vertexLambdas,he]
  change Real.log (finiteOriginScale t*vertexLambdas (.inl t) v 0/Real.sqrt 2)=
    (2*Real.log (finiteOriginScale t*incomingLambda (.inl t) v/Real.sqrt 2))/2
  rw [h0]
  ring

end WP.V5.Brownian.BC.CutMidpointProposal
