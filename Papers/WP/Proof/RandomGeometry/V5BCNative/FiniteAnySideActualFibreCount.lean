import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideActualFibreRotation

/-! Count the original contributing charts of each actual strict marked angle code. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open Common VertexRoot CyclicReroot FiniteUniformRootMark FiniteAnySidePriorProposal
open FiniteForestCoding RootPrefixGeometry
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

/-- At every original strict nonright marked angular code, the actual
chart contributions sum to one after the original inverse-degree bias. -/
theorem actualForestChartFibre_inverseDegree_sum (q : MarkedCode)
    (h : StrictAdmissible 0 q.1 q.2.1) (hN : noRightCubicAngles (forgetMark q)) :
    ∑' a : actualForestChartFibre q, (actualForestChartDegree q a : ℝ≥0∞)⁻¹ = 1 := by
  obtain ⟨d,e,hd,hDeg,_⟩ := chartSlotEquiv_of_unique_incoming (actualForestChartSuccessor q hN)
    (actualForestChartSuccessor_injective q hN) (actualForestChartSlotRank q)
    (actualForestChartDegree q) (fun a => (leafOrder _ _).isLt)
    (actualForestChartSuccessor_degree q hN) (actualForestChartSuccessor_slot q hN)
    (actualForestChartFibre_exists_unique_incoming q h hN)
  exact inverseDegree_tsum_of_chartSlotEquiv _ d hd e hDeg

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
