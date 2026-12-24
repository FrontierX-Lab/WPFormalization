import Papers.WP.Proof.Spectral.OperatorFormCore.Specification
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Spectral.ActualDualEnergy
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives

noncomputable section
set_option autoImplicit false
open Filter
open scoped ENNReal Topology UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.OperatorFormCore
open WP.V5.Task2.CriticalMoving ActualOperator

lemma actual_energy_eq_dualEnergy
 (Γ:Subgroup SL(2,ℝ))[DiscreteTopology Γ][IsCancelSMul Γ ℍ]
 (hG:PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))(u:ActualOperator.H Γ):
 WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG u=
   dualEnergy (laplacian Γ hG) u:=rfl

/-- CONDITIONAL ordinary applicability only. Its assumed target remains
uninhabited here. The graph-core condition is proved from the ORIGINAL
definition, without a source Sobolev-density or approximation field. -/
theorem actual_graph_approximation_of_formCoreTarget
 (h:NonnegativeSelfAdjointFormCoreTarget)
 (Γ:Subgroup SL(2,ℝ))[DiscreteTopology Γ][IsCancelSMul Γ ℍ]
 (hG:PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))
 (u:ActualOperator.H Γ)(hu:WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG u<⊤):
 ∃p:ℕ→compactCoreGraph Γ,
  Tendsto (fun j=>(p j).val.1) atTop (nhds u) ∧
  Tendsto (fun j=>WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG
    (u-(p j).val.1)) atTop (nhds 0) ∧
  Tendsto (fun j=>WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG
    (p j).val.1) atTop
    (nhds (WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG u)):=by
 have hD:compactCoreGraph Γ ≤ (laplacian Γ hG).graph:=by
   rw [laplacian_graph]
   exact (compactCoreGraph Γ).le_topologicalClosure
 have hcl:(compactCoreGraph Γ).topologicalClosure=(laplacian Γ hG).graph:=
   (laplacian_graph Γ hG).symm
 exact h (ActualOperator.H Γ) (laplacian Γ hG) (laplacian_selfAdjoint Γ hG)
   (laplacian_nonnegative Γ hG) (compactCoreGraph Γ) hD hcl u hu

/-- OWN raw-source extraction, still conditional on the uninhabited
generic theorem. Every approximant is a genuine original compact smooth
function; no model sequence or abstract Sobolev datum is substituted. -/
theorem actual_smooth_compact_approximation_of_formCoreTarget
 (h:NonnegativeSelfAdjointFormCoreTarget)
 (Γ:Subgroup SL(2,ℝ))[DiscreteTopology Γ][IsCancelSMul Γ ℍ]
 (hG:PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))
 (u:ActualOperator.H Γ)(hu:WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG u<⊤):
 ∃ (F:ℕ→ActualPDE.Surface Γ→ℂ)
   (hF:∀i,ActualPDE.IsSmoothSquareIntegrable Γ (F i)),
  (∀i,HasCompactSupport (F i)) ∧
  Tendsto (fun i=>(hF i).2.toLp (F i)) atTop (nhds u) ∧
  Tendsto (fun i=>WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG
    (u-(hF i).2.toLp (F i))) atTop (nhds 0) ∧
  Tendsto (fun i=>WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG
    ((hF i).2.toLp (F i))) atTop
    (nhds (WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG u)):=by
 obtain ⟨p,hp,hd,he⟩:=actual_graph_approximation_of_formCoreTarget h Γ hG u hu
 have hr:∀i,∃f:ActualPDE.Surface Γ→ℂ,
   ∃hf:ActualPDE.IsSmoothSquareIntegrable Γ f,
    HasCompactSupport f ∧ hf.2.toLp f=(p i).val.1:=by
   intro i
   obtain ⟨f,v,hf,_hv,hc,_hdf,hfp,_hvp⟩:=
     (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff Γ (p i).val).mp (p i).property
   exact ⟨f,hf,hc,hfp⟩
 choose F hF hc hEq using hr
 refine ⟨F,hF,hc,?_,?_,?_⟩
 · simpa only [hEq] using hp
 · simpa only [hEq] using hd
 · simpa only [hEq] using he

end WP.V5.Spectral.OperatorFormCore
