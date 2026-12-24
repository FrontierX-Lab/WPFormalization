import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiCauchy

/-! Simultaneous holomorphic reconstruction of a normalized germ from its derivatives. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

def directed (w : ℂ) : Plane × Plane →L[ℂ] Plane :=
  (w / 2) • ContinuousLinearMap.fst ℂ Plane Plane +
    (conj w / 2) • ContinuousLinearMap.snd ℂ Plane Plane

def sample (r : ℝ) (w : ℂ) : Plane × Plane →L[ℂ] ℂ :=
  (volume.real (ball (0 : ℂ) r))⁻¹ • ((scan r 0 w).comp (directed w))

theorem sample_continuous (r : ℝ) : Continuous (sample r) := by
  have hd : Continuous directed := by unfold directed; fun_prop
  have hc : Continuous (scan r 0) := by
    have hu : Continuous (Function.uncurry fun w t => average r (line 0 w t)) := by
      exact (average_continuous r).comp (show Continuous (fun p : ℂ × ℝ => line 0 p.1 p.2)
        from by unfold line; fun_prop)
    change Continuous (fun w => ∫ t in Ioc (0 : ℝ) 1, average r (line 0 w t))
    simp_rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hu continuous_const
  exact (hc.clm_comp hd).const_smul ((volume.real (ball (0 : ℂ) r))⁻¹)

variable {r : ℝ} {f : ℂ → ℂ} {p q : Plane}

theorem line_near {w z : ℂ} {t : ℝ} (hw : ‖w‖ ≤ r)
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ closedBall 0 r) :
    ‖line 0 w t + z‖ ≤ 2 * r := by
  refine (norm_add_le _ _).trans ?_
  rw [line, sub_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, two_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hw)
    (mem_closedBall_zero_iff.mp hz)

theorem sample_eq (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ ≤ 2 * r → DifferentiableAt ℂ f z ∧ ContDiffAt ℝ 1 f z)
    (h₀ : f 0 = 0) (hp : p =ᵐ[volume] dz f) (hq : q =ᵐ[volume] dbar f)
    (w : ℂ) (hw : ‖w‖ ≤ r) : sample r w (p, q) = f w := by
  have he : ∀ u : ℂ, ‖u‖ ≤ r → DifferentiableOn ℂ (fun z => f (u + z)) (closedBall 0 r) := by
    intro u hu z hz
    have ht : ‖u + z‖ ≤ 2 * r := (norm_add_le _ _).trans
      (by rw [two_mul]; exact add_le_add hu (mem_closedBall_zero_iff.mp hz))
    exact ((h _ ht).1.comp z (differentiableAt_id.const_add u)).differentiableWithinAt
  have hm : 0 < volume.real (ball (0 : ℂ) r) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  rw [sample, smul_apply, ContinuousLinearMap.comp_apply]
  change _ • scan r 0 w (direction w p q) = _
  have ha : direction w p q =ᵐ[volume] fun x => fderiv ℝ f x (w - 0) := by
    rw [sub_zero]
    exact direction_ae _ hp hq
  rw [scan_difference _ ha (fun _ ht _ hz => (h _ (line_near hw ht hz)).2)
    (he _ (by rw [norm_zero]; exact hr.le)) (he _ hw), h₀, sub_zero]
  exact inv_smul_smul₀ hm.ne' _

theorem observe (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ ≤ 2 * r → DifferentiableAt ℂ f z ∧ ContDiffAt ℝ 1 f z)
    (h₀ : f 0 = 0) (hp : p =ᵐ[volume] dz f) (hq : q =ᵐ[volume] dbar f)
    {w : ℂ} (hw : w ∈ ball 0 r) :
    extension r (sample r) w (p, q) = f w := by
  refine extension_apply (sample_continuous _) hw _ _ ?_ ?_
  · intro z hz
    exact (h z ((mem_closedBall_zero_iff.mp hz).trans (by linarith))).1.differentiableWithinAt
  intro z hz
  exact sample_eq hr h h₀ hp hq z (mem_sphere_zero_iff_norm.mp hz).le

end WP.Analysis.PlanarRegularity.Beltrami
