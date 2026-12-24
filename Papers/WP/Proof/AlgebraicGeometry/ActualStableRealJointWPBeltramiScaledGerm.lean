import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiObserve

/-! Joint analytic regularity near the central point in the reflected normalization. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {H : E → ℂ → ℂ} {μ : E → Coeff} {r : ℝ}

theorem scaled_germ (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hr : 0 < r)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) r) :
    ContDiffAt ℝ ω (fun v : E × ℂ => scale (H v.1) * H v.1 v.2) (x, 0) := by
  obtain ⟨δ, hδ, ht⟩ := exists_between (half_pos (lt_min hr zero_lt_one))
  have hk : 2 * δ < min r 1 := by linarith
  obtain ⟨hp, hq, hd⟩ := residual_family hμ h₀ hr hs h
  let A := extension δ (sample δ)
  let T := ContinuousLinearMap.restrictScalarsL ℂ (Plane × Plane) ℂ ℝ ℝ
  have hf : ContDiffAt ℝ ω (T ∘ A) 0 :=
    T.contDiff.contDiffAt.comp _ ((extension_analytic (sample_continuous δ) 0
      (mem_ball_self hδ)).restrictScalars.contDiffAt)
  have hm : ContDiffAt ℝ ω (fun v : E × ℂ => (T (A v.2)) (front (H v.1), back (H v.1)))
      (x, 0) :=
    (hf.comp (x, (0 : ℂ)) (f := Prod.snd) contDiffAt_snd).clm_apply
      ((hp.contDiffAt.prodMk hq.contDiffAt).comp (x, (0 : ℂ)) (f := Prod.fst) contDiffAt_fst)
  apply (hm.add contDiffAt_snd).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (hd.and h),
    continuousAt_snd.eventually (ball_mem_nhds (0 : ℂ) hδ)] with v hv hv'
  obtain ⟨⟨h₁, h₂⟩, _, hz, hc, hg, _, u, hu⟩ := hv
  have hb : ∀ z : ℂ, ‖z‖ ≤ 2 * δ →
      DifferentiableAt ℂ (residual (H v.1)) z ∧ ContDiffAt ℝ 1 (residual (H v.1)) z := by
    intro z hzt
    obtain ⟨ha, ha'⟩ := lt_min_iff.mp (hzt.trans_lt hk)
    have ha₀ := (hg z (mem_ball_zero_iff.mpr ha)).congr_of_eventuallyEq (double_in ha')
    exact ⟨(ha₀.const_mul _).sub differentiableAt_id, residual_smooth hu hz hc z ha'.ne⟩
  have he : residual (H v.1) 0 = 0 := by simp [residual, double, hz]
  have hn := observe hδ hb he h₁ h₂ hv'
  have hm' : ‖v.2‖ < 1 := (mem_ball_zero_iff.mp hv').trans
    ((show δ ≤ 2 * δ by linarith).trans_lt (lt_min_iff.mp hk).2)
  change _ = extension δ (sample δ) v.2 (front (H v.1), back (H v.1)) + v.2
  rw [hn, residual, double, ite_eq_left hm', sub_add_cancel]

end WP.Analysis.PlanarRegularity.Beltrami
