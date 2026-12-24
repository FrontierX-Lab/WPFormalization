import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteOriginCactusChain

/-! The original finite Budd–Curien cactus bound on the same physical
realization and its final origin cusp. The signed height is estimated on
every link of the original chain distance across the incoming edge.
Primary source: arXiv:2508.18792v1, §7.1, Lemma 32. -/
namespace WP.V5.Brownian.BC.Classical

theorem published_finite_origin_cactus : OriginCactusProposal.PriorFiniteCactusTarget := by
  exact actual_finite_origin_cactus

end WP.V5.Brownian.BC.Classical
