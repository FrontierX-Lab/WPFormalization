import Papers.WP.Proof.HigherOrder.V5ActualNormalizedFoldChart
import Papers.WP.Proof.Volumes.CriticalPhaseCalculus

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

def ActualGaussianUnits.phase {d : ℝ} (F : ActualGaussianUnits d)
    (q : ℂ × ℂ → ℂ) (v : ℂ × ℂ) : ℂ :=
  -(5/2:ℂ)*Complex.log (q v)-F.kernel.logZUnit (((y₀:ℂ)-v.1)*q v)+
    F.kernel.logZUnit ((y₀:ℂ)-v.1)-Complex.I*F.mean v.1*v.2

lemma ActualGaussianUnits.logZUnit_analytic {d : ℝ} (F : ActualGaussianUnits d) :
    AnalyticOnNhd ℂ F.kernel.logZUnit F.domain := by
  intro δ hδ
  have hp := F.positive δ hδ
  exact (((analyticAt_clog (Or.inl hp.1)).comp (F.A_analytic _ hδ)).add
    ((analyticAt_clog (Or.inl hp.2.1)).comp (F.a_analytic _ hδ))).add
      (analyticAt_const.mul ((analyticAt_clog (Or.inl hp.2.2.1)).comp (F.r_analytic _ hδ)))

lemma ActualGaussianUnits.phase_analytic {d : ℝ} (F : ActualGaussianUnits d)
    (V : Set ℂ) (hVsub : V ⊆ F.parameterDomain) (r : ℝ) (q : ℂ × ℂ → ℂ)
    (hq : AnalyticOnNhd ℂ q (V ×ˢ Metric.ball 0 r))
    (hbranch : ∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
      q (Y,u) ∈ Complex.slitPlane ∧
      (y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u) ∈ F.parameterDomain) :
    AnalyticOnNhd ℂ (F.phase q) (V ×ˢ Metric.ball 0 r) := by
  intro v hv
  have hqa := hq v hv
  have hb := hbranch v.1 hv.1 v.2 hv.2
  have harg : ((y₀:ℂ)-v.1)*q v ∈ F.domain := by
    have hm := hb.2
    change (y₀:ℂ)-((y₀:ℂ)-((y₀:ℂ)-v.1)*q v) ∈ F.domain at hm
    simpa only [sub_sub_cancel] using hm
  have hδ : (y₀:ℂ)-v.1 ∈ F.domain := hVsub hv.1
  have hinner : AnalyticAt ℂ (fun w : ℂ × ℂ => ((y₀:ℂ)-w.1)*q w) v :=
    (analyticAt_const.sub analyticAt_fst).mul hqa
  have hJinner := (F.logZUnit_analytic _ harg).comp
    (f := fun w : ℂ × ℂ => ((y₀:ℂ)-w.1)*q w) (x := v) hinner
  have hJbase := (F.logZUnit_analytic _ hδ).comp
    (f := fun w : ℂ × ℂ => (y₀:ℂ)-w.1) (x := v)
    (analyticAt_const.sub analyticAt_fst : AnalyticAt ℂ (fun w : ℂ × ℂ => (y₀:ℂ)-w.1) v)
  have hmean := (F.normalizers_analytic.2.1 v.1 (hVsub hv.1)).comp
    (f := Prod.fst) (x := v) analyticAt_fst
  exact (((analyticAt_const.mul ((analyticAt_clog hb.1).comp hqa)).sub hJinner).add hJbase).sub
    ((analyticAt_const.mul hmean).mul analyticAt_snd)

lemma ActualGaussianUnits.phase_axis {d : ℝ} (F : ActualGaussianUnits d)
    (V : Set ℂ) (q : ℂ × ℂ → ℂ) (haxis : ∀ Y ∈ V, q (Y,0)=1) :
    ∀ Y ∈ V, F.phase q (Y,0)=0 := by
  intro Y hY
  simp only [ActualGaussianUnits.phase,haxis Y hY,Complex.log_one,mul_zero,mul_one,
    zero_sub,neg_add_cancel,sub_zero]

/-- The coordinate reflection is exact on every angle fiber, including the
critical fiber. -/
lemma ActualGaussianUnits.phase_reflect {d : ℝ} (F : ActualGaussianUnits d)
    (q : ℂ × ℂ → ℂ) (δ u : ℂ) :
    F.phase q ((y₀:ℂ)-δ,u)=F.kernel.centeredPhase F.L
      (fun v : ℂ × ℂ => q ((y₀:ℂ)-v.1,v.2)) (δ,u) := by
  simp only [ActualGaussianUnits.phase,ActualGaussianUnits.mean,
    CriticalKernelUnits.centeredPhase,sub_sub_cancel]
  ring

end WP.HigherOrder.V5
