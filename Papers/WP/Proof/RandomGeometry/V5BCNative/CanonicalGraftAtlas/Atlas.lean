import Papers.WP.Proof.RandomGeometry.V5BCNative.CanonicalGraftAtlas.Edges

/-! Actual deterministic normalized atlas of the existing marked graft.
No quotient metric, properness, area, source law or limit is constructed here. -/
noncomputable section
namespace WP.V5.Brownian.BC.CanonicalGraftAtlas
open VertexRoot GraftRealizationProposal

def canonicalGraftAtlas (g : GraftedData) : GraftDevelopingAtlas g where
  chart := normalizedChart g
  root_chart := normalizedChart_root g
  edge_match v w j k t hp := normalizedChart_match g v w j k t hp

end WP.V5.Brownian.BC.CanonicalGraftAtlas
