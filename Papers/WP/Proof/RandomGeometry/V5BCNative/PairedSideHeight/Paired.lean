import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicLambda.EdgeLambda
import Papers.WP.Proof.RandomGeometry.V5BCNative.PairedSideHeight.Adjacent

/-! Every actual paired side has the physical height bound, even when it
is uncut. No assertion that its midpoint attains this bound is made. -/
noncomputable section
namespace WP.V5.Brownian.BC.PairedSideHeight
open Common VertexRoot CutMidpointProposal OriginCactusProposal
open WP.V5.Brownian.BC.Geometry CyclicReroot

lemma adjacent_physical_level (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (u v : Vertex (.inl t.val)) (j k : Fin 3) (hp : AdjacentSides (.inl t.val) u j v k) :
    physicalSideLevel t.val R u j=finitePhysicalEdgeLevel t.val R v := by
  rw [←actual_incoming_side_level]
  unfold physicalSideLevel
  rw [actual_AdjacentSides_lambda (.inl t.val) t.property u j v k hp,hp.1]

/-- Whole finite physical loop bound, for ALL true paired edges and ALL side
parameters, including uncut edges, nil/leaf and either orientation. -/
theorem actual_paired_side_height (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (u v : Vertex (.inl t.val)) (j k : Fin 3) (hp : Paired (.inl t.val) u j v k) (s : ℝ) :
    finiteSignedOriginDistance t.val R
      (pieceMap (.inl t.val) R.geometry.regular.metric u (triangleSide j s))≤physicalSideLevel t.val R u j := by
  rcases hp with hp | hp
  · rw [adjacent_physical_level t R u v j k hp]
    exact (actual_adjacent_side_height t R u v j k hp s).1
  · let a := vertexCentre (.inl t.val) v k+vertexCentre (.inl t.val) u j-s
    have hh := (actual_adjacent_side_height t R v u k j hp a).2
    have he : vertexCentre (.inl t.val) v k+vertexCentre (.inl t.val) u j-a=s := by dsimp only [a];ring
    rw [he] at hh
    rw [hp.1] at hh
    rw [hp.1,actual_incoming_side_level]
    exact hh

end WP.V5.Brownian.BC.PairedSideHeight
