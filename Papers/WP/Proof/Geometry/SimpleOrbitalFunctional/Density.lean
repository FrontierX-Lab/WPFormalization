import Papers.WP.Proof.Geometry.SimpleSmallWaist.FullL1
import Papers.WP.Proof.Coefficients.V5PlanarCapSeries.AnalyticUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

noncomputable section
open scoped Classical Topology
universe u v
namespace WP.V5.Stage1.SimpleFunctional
open Set Filter MeasureTheory WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SmallWaist WP.V5.Stage1.PositivePlanar

lemma positive_parent_mem (lam : ℝ) (hlam : 0<lam) :
    XR (densityY lam) ∈ Ioo (0 : ℝ) xCritical := by
  have hs := (WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
  simpa only [show 2*(lam/2)=lam by ring] using hs

/-- Continuity is derived from the literal same-G cap series and the
actual boundary profile, with no supplied density-continuity premise. -/
theorem density_continuousOn (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L : ℝ) (hL : 0≤L) :
    ContinuousOn (fun lam => positivePlanarDensity P G lam L) (Ioi (0 : ℝ)) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hY : Continuous (fun lam : Ioi (0 : ℝ) => densityY (lam : ℝ)) :=
    continuousOn_iff_continuous_domRestrict.mp
      (WP.Analysis.chain_densityY_continuousOn.mono Ioi_subset_Ici_self)
  have hx : Continuous (fun lam : Ioi (0 : ℝ) => XR (densityY (lam : ℝ))) :=
    WP.XR_continuous.comp hY
  let Y : Ioi (0 : ℝ) → Icc (0 : ℝ) y₀ := fun lam =>
    ⟨densityY lam,⟨(WP.Analysis.densityY_spec _ lam.property.le).1.1,
      (WP.Analysis.densityY_spec _ lam.property.le).1.2.le⟩⟩
  have hYsub : Continuous Y := hY.subtype_mk _
  have hpair : Continuous (fun lam : Ioi (0 : ℝ) => (Y lam,L)) :=
    hYsub.prodMk continuous_const
  have hb : Continuous (fun lam : Ioi (0 : ℝ) => boundaryFactor (densityY lam) L) := by
    change Continuous (fun lam : Ioi (0 : ℝ) => boundaryFactor (Y lam) L)
    simpa only [Function.comp_def] using WP.boundaryFactor_joint_continuous.comp hpair
  have hxC : Continuous (fun lam : Ioi (0 : ℝ) => (XR (densityY lam) : ℂ)) :=
    Complex.continuous_ofReal.comp hx
  have hcC : Continuous (fun lam : Ioi (0 : ℝ) =>
      planarCapSeries P G L (XR (densityY lam) : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro lam
    have hball : (XR (densityY lam) : ℂ)∈Metric.ball (0 : ℂ) xCritical := by
      simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (positive_parent_mem lam lam.property).1] using
          (positive_parent_mem lam lam.property).2
    have hp : ContinuousAt (planarCapSeries P G L) (XR (densityY lam) : ℂ) :=
      ((WP.V5.CoefficientsVolume.PlanarCap.cap_analytic P G L hL) _ hball).continuousAt
    have hx0 : ContinuousAt (fun nu : Ioi (0 : ℝ) => (XR (densityY nu) : ℂ)) lam :=
      hxC.continuousAt
    simpa only [Function.comp_def] using (show ContinuousAt
      ((planarCapSeries P G L) ∘ (fun nu : Ioi (0 : ℝ) => (XR (densityY nu) : ℂ))) lam from
        hp.comp (f := fun nu : Ioi (0 : ℝ) => (XR (densityY nu) : ℂ)) (x := lam) hx0)
  have hc : Continuous (fun lam : Ioi (0 : ℝ) =>
      (planarCapSeries P G L (XR (densityY lam) : ℂ)).re) := Complex.continuous_re.comp hcC
  change Continuous (fun lam : Ioi (0 : ℝ) =>
    (lam : ℝ)/((2*Real.pi^2)*XR (densityY lam))*boundaryFactor (densityY lam) L*
      (planarCapSeries P G L (XR (densityY lam))).re)
  have hA : Continuous (fun lam : Ioi (0 : ℝ) =>
      (lam : ℝ)/((2*Real.pi^2)*XR (densityY lam))) :=
    continuous_subtype_val.div (continuous_const.mul hx)
      (fun lam => mul_ne_zero (by positivity) (positive_parent_mem lam lam.property).1.ne')
  exact (hA.mul hb).mul hc

end WP.V5.Stage1.SimpleFunctional
