import Papers.WP.Proof.RandomGeometry.V5BCNative.CutMidpointProposal.PhysicalSide

/-! UNINHABITED narrow old Voronoi/cut-edge candidate. No root-height zero,
all-edge farthest-point, infinite, Palm or ball conclusion is asserted. -/
noncomputable section
namespace WP.V5.Brownian.BC.CutMidpointProposal
open Common OriginCactusProposal VertexRoot
open WP.V5.Brownian.BC.Geometry

/-- BC Prop4 pp24–25 and §4.2 p28, with the SAME finite Delaunay gluing and
actual origin cusp of §7.1 pp69–70: a cut-edge midpoint lies on the origin
Voronoi diagram and has its physical signed half-length. TYPE ONLY; normal
finite dictionary and this exact adaptation need independent Root review. -/
def PriorFiniteCutMidpointTarget : Prop :=
  ∀ (t : StrictFiniteTree 0) (R : FiniteRealization t.val),
    ∀ (v w : Vertex (.inl t.val)) (j k : Fin 3), CutPair (.inl t.val) v j w k →
      finiteSignedOriginDistance t.val R
        (pieceMap (.inl t.val) R.geometry.regular.metric v
          (triangleSide j (vertexCentre (.inl t.val) v j)))=
        physicalSideLevel t.val R v j

end WP.V5.Brownian.BC.CutMidpointProposal
