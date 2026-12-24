import Papers.WP.Proof.RandomGeometry.V5BCNative.AreaPointAugmentation.CornerRotation

/-! Uninhabited deterministic inverse finite blob-gluing proposal.
This is not the finite probability recipe. It claims no probability law,
area bias, measurable decoder, triangle-point matching or v5 limit. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteForestCodingProposal
open Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal
open WP.V5.Brownian.BC.Geometry

/-- Exact finite blob gluing/rerooting dictionary, pending primary review.
ALL graph vertices, leaf types, paired ports, cyclic rotations, one positive
lambda gauge, selected root vertex/corner and total leaf count are those in
the existing BaseRep. The recorded triangle point is deliberately absent. -/
def PriorFiniteForestBaseCodingTarget : Prop :=
  ∀ d : FiniteForestSeed, BlobPatchCell d.1 d.2.1.1 →
    (∀ p : BlackPort d.1, StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2) →
    ∃ q : MarkedCode,
      StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2 ∧
      FiniteMarkedForestBaseRepresents q d

end WP.V5.Brownian.BC.FiniteForestCodingProposal
