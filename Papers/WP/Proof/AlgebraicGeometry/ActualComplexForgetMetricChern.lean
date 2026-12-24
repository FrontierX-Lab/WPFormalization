import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetReadMetric
/-! The normalized real Chern form is computed by the chart Hessian of the log metric. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m : Hermitian.Metric (line B l))

theorem log_chern {i : Index Z} {t : Model e} (hi : t ∈ (Q i).coordinates.domain) :
    realLineChernForm (Hermitian.form (m.normSq i)) t =
      extDeriv (dc (Hermitian.J e) (logMetric m i)) t := by
  have h : (fun y => (Real.exp (logMetric m i y) : ℂ)) =ᶠ[𝓝 t]
      fun y => (m.normSq i y : ℂ) := by
    filter_upwards [(Q i).coordinates.isOpen.eventually_mem hi] with y hy
    rw [logMetric,Real.exp_log (m.positive i y hy)]
  have hc : Hermitian.form (fun y => Real.exp (logMetric m i y)) =ᶠ[𝓝 t]
      Hermitian.form (m.normSq i) := by
    filter_upwards [h.eventually_nhds] with y hy
    change (fun z => (Real.exp (logMetric m i z) : ℂ)) =ᶠ[𝓝 y] fun z => (m.normSq i z : ℂ) at hy
    unfold Hermitian.form complexLineGaugeForm
    dsimp only
    rw [hy.eq_of_nhds,hy.fderiv_eq]
  rw [← exp_curvature (log_smooth m hi),realLineChernForm,realLineChernForm,hc.extDeriv_eq]

omit [∀ i, LocallyOfFiniteType (Z i).ground] in
theorem cast_curvature {L M : OpenComplexLineFrames (realDiagram B)} (h : L = M)
    (c : OpenComplexLineConnection (realDiagram B) L) :
    (h ▸ c : OpenComplexLineConnection (realDiagram B) M).curvature = c.curvature := by
  subst M
  rfl

theorem real_chern :
    (chern B l m).curvature = (changeMap B).pullbackForm
      (m.connection (fun a => a.branch.analytic) (change_holomorphic B l)).curvature := by
  unfold chern
  apply Eq.trans _ ((changeMap B).curvature_pullbackLineConnection _)
  exact cast_curvature (change_real B l) _
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
