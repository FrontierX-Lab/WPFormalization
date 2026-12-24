import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCuts.RootGap
import Papers.WP.Proof.RandomGeometry.V5BCNative.CompletionOriginBarrier.ChainBounds

/-! Finite BC32 at the SAME glued point proves the whole separating edge
height UPPER bound. This needs no cut or midpoint=farthest assumption. -/
noncomputable section
namespace WP.V5.Brownian.BC.PairedSideHeight
open Common VertexRoot HeadBlob CompletionOriginBarrier CutMidpointProposal OriginCactusProposal
open WP.V5.Brownian.BC.Geometry CyclicReroot

lemma adjacent_child_region (c : Code) (u v : Vertex c) (j k : Fin 3)
    (hp : AdjacentSides c u j v k) :
    ∃ a : List Bool,v.val=some a ∧ ¬Below c a u ∧ Below c a v := by
  rcases hp with ⟨hk,a,hv,ha | ha⟩
  · obtain ⟨rfl,hu,hj⟩ := ha
    refine ⟨[],hv,?_,[],hv,List.prefix_refl _⟩
    rintro ⟨p,hp,_⟩
    rw [hu] at hp
    cases hp
  · obtain ⟨b,d,ha,hu,hj⟩ := ha
    refine ⟨a,hv,?_,a,hv,List.prefix_refl _⟩
    rintro ⟨p,hp,hpre⟩
    have he : p=b := Option.some.inj (hp.symm.trans hu)
    have hl := hpre.length_le
    rw [he,ha,List.length_append,List.length_singleton] at hl
    omega

lemma actual_adjacent_side_height (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (u v : Vertex (.inl t.val)) (j k : Fin 3) (hp : AdjacentSides (.inl t.val) u j v k)
    (s : ℝ) :
    finiteSignedOriginDistance t.val R (pieceMap (.inl t.val) R.geometry.regular.metric u (triangleSide j s))≤
      finitePhysicalEdgeLevel t.val R v ∧
    finiteSignedOriginDistance t.val R (pieceMap (.inl t.val) R.geometry.regular.metric v
      (triangleSide k (vertexCentre (.inl t.val) u j+vertexCentre (.inl t.val) v k-s)))≤
      finitePhysicalEdgeLevel t.val R v := by
  obtain ⟨a,hv,hu,hvB⟩ := adjacent_child_region (.inl t.val) u v j k hp
  have hEq := projection_eq_of_glue (.inl t.val) R.geometry.regular.metric
    (u,triangleSide j s)
    (v,triangleSide k (vertexCentre (.inl t.val) u j+vertexCentre (.inl t.val) v k-s))
    (Or.inl (Or.inl ⟨u,v,j,k,s,hp,rfl,rfl⟩))
  have hBC := (Classical.published_finite_origin_cactus t R).2 a v hv u v hu hvB
    (triangleSide j s) (triangleSide k (vertexCentre (.inl t.val) u j+vertexCentre (.inl t.val) v k-s))
  change pieceMap (.inl t.val) R.geometry.regular.metric u (triangleSide j s)=
    pieceMap (.inl t.val) R.geometry.regular.metric v
      (triangleSide k (vertexCentre (.inl t.val) u j+vertexCentre (.inl t.val) v k-s)) at hEq
  rw [hEq,dist_self] at hBC
  rw [hEq]
  constructor <;> linarith [le_max_right 0
    (finiteSignedOriginDistance t.val R (pieceMap (.inl t.val) R.geometry.regular.metric v
      (triangleSide k (vertexCentre (.inl t.val) u j+vertexCentre (.inl t.val) v k-s)))-
        finitePhysicalEdgeLevel t.val R v)]

end WP.V5.Brownian.BC.PairedSideHeight
