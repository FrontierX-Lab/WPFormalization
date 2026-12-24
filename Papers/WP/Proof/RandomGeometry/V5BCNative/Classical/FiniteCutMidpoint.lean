import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinCutMidpoint

/-! The original finite BC4/7.1 cut-midpoint identity, with the actual
final origin cusp and its physical height-one horocycle. The Klein seam
argument includes the two folded leaves and the nonobtuse equality cases.
Root approval 0b239e2deefe1926ec7bbbee8d3320f5b74029285184c3a1badd4e957663ae29.
Primary source: Budd–Curien arXiv:2508.18792v1, Proposition 4 and §4.2. -/
namespace WP.V5.Brownian.BC.Classical

theorem published_finite_cut_midpoint : CutMidpointProposal.PriorFiniteCutMidpointTarget := by
  exact actual_finite_cut_midpoint_signed_distance

end WP.V5.Brownian.BC.Classical
