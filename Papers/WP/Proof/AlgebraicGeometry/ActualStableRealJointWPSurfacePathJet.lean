import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathSub

/-! The local Beltrami ratio is holomorphic as a function of the complex jets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

def jet (b : ℂ → E) (w : ℂ) : E × E × E :=
  (b w, fderiv ℝ b w 1, fderiv ℝ b w Complex.I)

def quotient (f : E → ℂ) (q : E × E × E) : ℂ :=
  (fderiv ℂ f q.1 q.2.1 + Complex.I * fderiv ℂ f q.1 q.2.2) /
    (fderiv ℂ f q.1 q.2.1 - Complex.I * fderiv ℂ f q.1 q.2.2)

variable {q : E × E × E} {f : E → ℂ}

theorem quotient_analytic (h : AnalyticAt ℂ f q.1)
    (hd : fderiv ℂ f q.1 q.2.1 - Complex.I * fderiv ℂ f q.1 q.2.2 ≠ 0) :
    AnalyticAt ℂ (quotient f) q := by
  have ha : AnalyticAt ℂ (fun t : E × E × E => fderiv ℂ f t.1) q :=
    h.fderiv.comp (f := Prod.fst) analyticAt_fst
  have hb : AnalyticAt ℂ (fun t : E × E × E => fderiv ℂ f t.1 t.2.1) q :=
    ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp
      (ha.prod (analyticAt_fst.comp analyticAt_snd))
  have hc : AnalyticAt ℂ (fun t : E × E × E => fderiv ℂ f t.1 t.2.2) q :=
    ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp
      (ha.prod (analyticAt_snd.comp analyticAt_snd))
  exact (hb.add (analyticAt_const.mul hc)).div (hb.sub (analyticAt_const.mul hc)) hd

theorem jet_cont {b : ℂ → E} {w : ℂ} (h : ContDiffAt ℝ 1 b w) :
    ContinuousAt (jet b) w := by
  have hm := h.continuousAt_fderiv (by simp)
  exact h.continuousAt.prodMk
    ((hm.clm_apply continuousAt_const).prodMk (hm.clm_apply continuousAt_const))

end WP.Analysis.PlanarRegularity.Beltrami
