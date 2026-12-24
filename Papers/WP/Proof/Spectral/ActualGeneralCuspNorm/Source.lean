import Papers.WP.Proof.Spectral.OperatorFormCore.Classical
import Papers.WP.Proof.Spectral.ActualFilledL2Transfer.FormCoreNorm
import Papers.WP.Proof.Spectral.OriginalRayleigh.Actual

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
namespace WP.V5.Spectral.GeneralCuspNorm
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea
open WP.V5.Task2.CriticalMoving

/-- Genuine original smooth compact form approximation. The ONE precise
approved ordinary operator-core theorem is consumed internally. -/
theorem actual_original_compact_form_approximation
 (Γ:Subgroup SL(2,ℝ))[DiscreteTopology Γ][IsCancelSMul Γ ℍ]
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
 (u:ActualOperator.H Γ)
 (hu:WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG u<⊤):
 ∃ (F:ℕ→ActualPDE.Surface Γ→ℂ)
   (hF:∀i,ActualPDE.IsSmoothSquareIntegrable Γ (F i)),
  (∀i,HasCompactSupport (F i)) ∧
  Tendsto (fun i=>(hF i).2.toLp (F i)) atTop (nhds u) ∧
  Tendsto (fun i=>WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG
    (u-(hF i).2.toLp (F i))) atTop (nhds 0) ∧
  Tendsto (fun i=>WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG
    ((hF i).2.toLp (F i))) atTop
    (nhds (WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG u)):=
 OperatorFormCore.actual_smooth_compact_approximation_of_formCoreTarget
   OperatorFormCore.Classical.nonnegative_selfAdjoint_form_core Γ hG u hu

/-- Each approximant also has GENUINELY finite original energy. This
stronger output comes from the actual graph pair and its represented
operator domain, rather than a new approximation hypothesis. -/
theorem actual_original_finite_energy_compact_approximation
 (Γ:Subgroup SL(2,ℝ))[DiscreteTopology Γ][IsCancelSMul Γ ℍ]
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
 (u:ActualOperator.H Γ)
 (hu:WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG u<⊤):
 ∃ (F:ℕ→ActualPDE.Surface Γ→ℂ)
   (hF:∀i,ActualPDE.IsSmoothSquareIntegrable Γ (F i)),
  (∀i,HasCompactSupport (F i)) ∧
  (∀i,WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG ((hF i).2.toLp (F i))<⊤) ∧
  Tendsto (fun i=>(hF i).2.toLp (F i)) atTop (nhds u) ∧
  Tendsto (fun i=>WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG
    (u-(hF i).2.toLp (F i))) atTop (nhds 0) ∧
  Tendsto (fun i=>WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG
    ((hF i).2.toLp (F i))) atTop
    (nhds (WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG u)):=by
 obtain ⟨p,hp,hd,he⟩:=OperatorFormCore.actual_graph_approximation_of_formCoreTarget
   OperatorFormCore.Classical.nonnegative_selfAdjoint_form_core Γ hG u hu
 have hr:∀i,∃f:ActualPDE.Surface Γ→ℂ,
   ∃hf:ActualPDE.IsSmoothSquareIntegrable Γ f,
    HasCompactSupport f ∧ hf.2.toLp f=(p i).val.1:=by
   intro i
   obtain ⟨f,v,hf,_hv,hc,_hdf,hfp,_hvp⟩:=
     (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff Γ (p i).val).mp (p i).property
   exact ⟨f,hf,hc,hfp⟩
 choose F hF hc hEq using hr
 refine ⟨F,hF,hc,?_,?_,?_,?_⟩
 · intro i
   have hg:(p i).val∈(ActualOperator.laplacian Γ hG).graph:=by
     rw [ActualOperator.laplacian_graph]
     exact (ActualOperator.compactCoreGraph Γ).le_topologicalClosure (p i).property
   obtain ⟨v,hv,_hAv⟩:=(LinearPMap.mem_graph_iff (ActualOperator.laplacian Γ hG)).mp hg
   rw [hEq i,←hv,OriginalRayleigh.source_energy_eq_domain_inner Γ hG v]
   exact ENNReal.ofReal_lt_top
 · simpa only [hEq] using hp
 · simpa only [hEq] using hd
 · simpa only [hEq] using he

variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- The ORIGINAL9/8 displayed norm inequality for ALL original L2
representatives with actual canonical energy. No smoothness, density,
approximation, desired norm, or general-H1 result parameter remains. -/
theorem actual_original_general_norm_control
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f:ActualPDE.Surface C.lift.group→ℂ)
 (hf:MemLp f 2 (OrbitSurface.area C.lift.group)):
 (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group)≤
   9*(∫⁻x,ENNReal.ofReal (‖extendFunction C f x‖^2) ∂filledModifiedMeasure C)+
   8*WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.toLp f):=
 FilledL2Transfer.actual_modified_norm_control_of_formCoreTarget C
   OperatorFormCore.Classical.nonnegative_selfAdjoint_form_core hG f hf

/-- The SAME general norm inequality with the energy of ANY genuine
original weak gradient, including every original weak H1 function. This
does not by itself assert the filled function's global H1 membership. -/
theorem actual_original_weak_H1_norm_control
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f:ActualPDE.Surface C.lift.group→ℂ)
 (hf:MemLp f 2 (OrbitSurface.area C.lift.group))
 (gx gy:WP.V5.Stage1.FermiCollar.ClassicalTargets.Plane→ℂ)
 (hw:WP.V5.Stage1.FermiCollar.ClassicalTargets.IsWeakGradient C.lift.group f gx gy):
 (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group)≤
   9*(∫⁻x,ENNReal.ofReal (‖extendFunction C f x‖^2) ∂filledModifiedMeasure C)+
   8*WP.V5.Stage1.FermiCollar.ClassicalTargets.gradientEnergy C.lift.group gx gy:=
 FilledL2Transfer.actual_weak_gradient_norm_control_of_formCoreTarget C
   OperatorFormCore.Classical.nonnegative_selfAdjoint_form_core hG f hf gx gy hw

end WP.V5.Spectral.GeneralCuspNorm
