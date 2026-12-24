import Papers.WP.Proof.Spectral.ActualConjugation.L2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualConjugation
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Every ACTUAL compact differential graph pair is taken to another
pair on the SAME quotient, actual area and original PDE. -/
theorem compactCorePairs_conjugate (p:ActualPDE.L2Space Γ×ActualPDE.L2Space Γ)
    (hp:p∈ActualOperator.compactCorePairs Γ) :
    actualPairConjugate Γ p∈ActualOperator.compactCorePairs Γ := by
  obtain ⟨u,v,hu,hv,hcompact,hP,huEq,hvEq⟩:=hp
  refine ⟨(fun q=>star (u q)),(fun q=>star (v q)),smoothSquareIntegrable_conjugate Γ u hu,
    hv.star,hasCompactSupport_conjugate Γ u hcompact,?_,?_,?_⟩
  · intro z
    rw [positiveHyperbolicExpression_conjugate,hP z]
  · change _=actualConjugate Γ p.1
    exact (actualConjugate_toLp Γ u hu.2).symm.trans (congrArg (actualConjugate Γ) huEq)
  · change _=actualConjugate Γ p.2
    exact (actualConjugate_toLp Γ v hv).symm.trans (congrArg (actualConjugate Γ) hvEq)

/-- Complex linear combinations remain in the graph because actual
conjugation conjugates the coefficients; it is not falsely complex-linear. -/
theorem compactCoreGraph_conjugate (p:ActualPDE.L2Space Γ×ActualPDE.L2Space Γ)
    (hp:p∈ActualOperator.compactCoreGraph Γ) :
    actualPairConjugate Γ p∈ActualOperator.compactCoreGraph Γ := by
  change p∈Submodule.span ℂ (ActualOperator.compactCorePairs Γ) at hp
  induction hp using Submodule.span_induction with
  | mem p hp => exact Submodule.subset_span (compactCorePairs_conjugate Γ p hp)
  | zero => simpa only [map_zero] using (ActualOperator.compactCoreGraph Γ).zero_mem
  | add p q hp hq ihp ihq =>
    simpa only [map_add] using (ActualOperator.compactCoreGraph Γ).add_mem ihp ihq
  | smul c p hp ihp =>
    rw [actualPairConjugate_complex_smul]
    exact (ActualOperator.compactCoreGraph Γ).smul_mem (star c) ihp

/-- Continuity transports the true compact graph stability through the
original topological closure. No self-adjointness or spectral assertion
is presumed to obtain this conjugation dictionary. -/
theorem closedDifferentialGraph_conjugate (p:ActualPDE.L2Space Γ×ActualPDE.L2Space Γ)
    (hp:p∈ActualOperator.closedDifferentialGraph Γ) :
    actualPairConjugate Γ p∈ActualOperator.closedDifferentialGraph Γ := by
  have hmap:MapsTo (actualPairConjugate Γ) (ActualOperator.compactCoreGraph Γ)
      (ActualOperator.compactCoreGraph Γ):=fun q hq=>compactCoreGraph_conjugate Γ q hq
  exact hmap.closure (actualPairConjugate Γ).continuous hp
end WP.V5.Spectral.ActualConjugation
