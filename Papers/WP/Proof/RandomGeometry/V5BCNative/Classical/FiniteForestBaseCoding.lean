import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestFinalMarking

/-! The deterministic finite blob-gluing and rerooting dictionary of
Budd–Curien, pp. 20–22, 26–28 and 47–48. The original forest incidence,
the common lambda gauge and the selected corner come from the finite tree. -/
noncomputable section
namespace WP.V5.Brownian.BC.Classical

theorem published_finite_forest_base_coding :
    FiniteForestCodingProposal.PriorFiniteForestBaseCodingTarget := by
  exact FiniteForestCoding.finite_forest_base_coding_native

end WP.V5.Brownian.BC.Classical
