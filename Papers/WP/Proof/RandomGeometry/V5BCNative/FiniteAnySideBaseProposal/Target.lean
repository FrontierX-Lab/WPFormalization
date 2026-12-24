import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySidePriorProposal.Representation
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySidePriorProposal.FiniteRecipe

/-! Narrow TYPE-ONLY finite published BC recipe candidate. Exactly the
terminal triangle-point matching conjunct is removed from the frozen full
representation. All actual graph, lambda, vertex and corner data remain.
BC explicitly defines P^n and T_n for n>=2, including the unit n2 tree;
native N=n-1>0 therefore includes N1 and its actual three-cusp sphere. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal
open Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal MeasureTheory Set
open WP.V5.Brownian.BC.Geometry CyclicReroot

def FiniteMarkedForestBaseRepresents (q : MarkedCode) (d : FiniteForestSeed) : Prop :=
  BlobPatchCell d.1 d.2.1.1 ∧ forestLeafCount d = q.1.numLeaves + 1 ∧
  ∃ (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3) (gauge : ℝ),
    0 < gauge ∧
    (∀ v, IsLeaf (.inl (forgetMark q)) v ↔ forestLeaf d (e v)) ∧
    (∀ v w j k, Paired (.inl (forgetMark q)) v j w k ↔
      forestPaired d (e v) (turnSide (r v) j) (e w) (turnSide (r w) k)) ∧
    (∀ v j, forestLambda d (e v) (turnSide (r v) j) =
      gauge * vertexLambdas (.inl (forgetMark q)) v j) ∧
    e (finiteMarkedVertex q) = Sum.inl d.2.1.2.1 ∧
    turnSide (r (finiteMarkedVertex q)) (finiteMarkedPort q) = forestMarkedPort d

/-- Unasserted base recipe. The existing full point-carrying laws remain
its marginals, but no matching or relation of their two area points is
asserted. The root's plane tree, labels, vertex and corner are matched. -/
def PriorFiniteAnySideBaseRecipe : Prop :=
  ∀ N : ℕ, 0 < N →
    ∃ joint : Measure (MarkedCode × FiniteForestSeed), IsProbabilityMeasure joint ∧
      joint.map Prod.fst = markedCodeLaw 0 N ∧
      joint.map Prod.snd = authorConditionedForestLaw (N+1) ∧
      ∀ᵐ p ∂joint, FiniteMarkedForestBaseRepresents p.1 p.2

theorem full_representation_implies_base (q : MarkedCode) (d : FiniteForestSeed)
    (h : FiniteMarkedForestRepresents q d) : FiniteMarkedForestBaseRepresents q d := by
  rcases h with ⟨hc,hn,e,r,gauge,hg,hL,hP,hLambda,hV,hCorner,_⟩
  exact ⟨hc,hn,e,r,gauge,hg,hL,hP,hLambda,hV,hCorner⟩

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
