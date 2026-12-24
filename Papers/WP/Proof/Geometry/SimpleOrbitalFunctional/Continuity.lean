import Papers.WP.Proof.Geometry.SimpleOrbitalFunctional.Density
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical Topology
universe u v
namespace WP.V5.Stage1.SimpleFunctional
open Set Filter MeasureTheory WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SmallWaist WP.V5.Stage1.PositivePlanar

/-- One actual integrable majorant on every fixed compact positive density
interval and physical length box, including zero waist. -/
lemma integrand_compact_majorant (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀t : ℝ,W (-t)=W t) (a b : ℝ) (ha : 0<a) (R : ℝ) :
    ∃M : ℝ,0<M ∧ IntegrableOn (fun t => M*(t*|simpleWaistWeight W t|)) (Icc (0 : ℝ) R) ∧
      ∀lam∈Icc a b,∀t∈Icc (0 : ℝ) R,|limitIntegrand P G lam W t|≤M*(t*|simpleWaistWeight W t|) := by
  obtain ⟨M,hM,hMb⟩ := limiting_planar_density_compact_upper P G a b ha R
  refine ⟨M,hM,(waist_jacobian_integrable_box W hsmooth hsupport heven R).const_mul M,?_⟩
  intro lam hlam t ht
  exact limit_integrand_abs_upper P G lam W t M ht.1 (hMb lam hlam t ht)

/-- The original full repetition-weighted SIMPLE functional is continuous
at every positive density. The small-waist logarithmic singularity is
controlled by the proved genuine compact-density majorant. -/
theorem fullLimit_continuousAt (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀t : ℝ,W (-t)=W t) (lam : ℝ) (hlam : 0<lam) :
    ContinuousAt (fun nu => fullLimit P G nu W) lam := by
  obtain ⟨R,_K,hR,_hK,_hb,hzero⟩ :=
    WP.V5.CoefficientsVolume.SimpleWaist.compact_test_bounds W hsmooth.continuous hsupport
  have hR0 : 0≤R := by linarith
  obtain ⟨M,_hM,hMi,hMb⟩ := integrand_compact_majorant P G W hsmooth hsupport heven
    (lam/2) (lam+1) (by positivity) R
  have hbox : ∀ᶠnu in 𝓝 lam,nu∈Icc (lam/2) (lam+1) :=
    Icc_mem_nhds (by linarith) (by linarith)
  have ht : ContinuousAt (fun nu => ∫t in Icc (0 : ℝ) R,limitIntegrand P G nu W t) lam := by
    apply tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Icc (0 : ℝ) R))
      (fun t => M*(t*|simpleWaistWeight W t|))
    · filter_upwards [hbox] with nu hnu
      exact (limit_integrand_integrable_box P G nu (by linarith [hnu.1]) W hsmooth hsupport heven R hR0).aestronglyMeasurable
    · filter_upwards [hbox] with nu hnu
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      exact hMb nu hnu t ht
    · exact hMi
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hd : ContinuousAt (fun nu => positivePlanarDensity P G nu t) lam :=
        (density_continuousOn P G t ht.1).continuousAt (isOpen_Ioi.mem_nhds hlam)
      exact (continuousAt_const.mul (continuousAt_const.mul hd)).tendsto
  have heq : (fun nu => fullLimit P G nu W)=
      (fun nu => ∫t in Icc (0 : ℝ) R,limitIntegrand P G nu W t) :=
    funext fun nu => fullLimit_eq_box P G nu W R hzero
  rw [heq]
  exact ht

/-- No endpoint extension at density zero or infinity is asserted. -/
theorem fullLimit_continuousOn (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀t : ℝ,W (-t)=W t) :
    ContinuousOn (fun lam => fullLimit P G lam W) (Ioi (0 : ℝ)) := by
  intro lam hlam
  exact (fullLimit_continuousAt P G W hsmooth hsupport heven lam hlam).continuousWithinAt

theorem fullLimit_uniformContinuousOn_compact (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀t : ℝ,W (-t)=W t) (a b : ℝ) (ha : 0<a) :
    UniformContinuousOn (fun lam => fullLimit P G lam W) (Icc a b) := by
  apply isCompact_Icc.uniformContinuousOn_of_continuous
  exact (fullLimit_continuousOn P G W hsmooth hsupport heven).mono (fun _ h => ha.trans_le h.1)

end WP.V5.Stage1.SimpleFunctional
