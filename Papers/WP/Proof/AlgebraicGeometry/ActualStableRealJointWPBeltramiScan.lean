import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiAverage

/-! Segment integration of a planar derivative gives exact differences at analytic germs. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric

variable {a b : ℂ} {r : ℝ} {f : ℂ → ℂ}

private theorem path_integral (z : ℂ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (line a b t + z)) :
    (∫ t in Ioc (0 : ℝ) 1, fderiv ℝ f (line a b t + z) (b - a)) =
      f (b + z) - f (a + z) := by
  let γ := fun t => line a b t + z
  have hγ (t : ℝ) : HasDerivAt γ (b - a) t := by
    simpa only [one_smul, γ, line] using!
      ((((hasDerivAt_id' t).smul_const (b - a)).const_add a).add_const z)
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt (f ∘ γ)
      (fderiv ℝ f (line a b t + z) (b - a)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    exact ((h t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hi : ContinuousOn (fun t => fderiv ℝ f (line a b t + z) (b - a)) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (((h t ht).continuousAt_fderiv one_ne_zero).comp (f := γ)
      (hγ t).continuousAt).clm_apply continuousAt_const |>.continuousWithinAt
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hi.integrableOn_Icc)]
  simp [γ, line]

theorem scan_difference (p : Plane) (hp : p =ᵐ[volume] fun x => fderiv ℝ f x (b - a))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (0 : ℂ) r, ContDiffAt ℝ 1 f (line a b t + z))
    (ha : DifferentiableOn ℂ (fun z => f (a + z)) (closedBall 0 r))
    (hb : DifferentiableOn ℂ (fun z => f (b + z)) (closedBall 0 r)) :
    scan r a b p = volume.real (ball (0 : ℂ) r) • (f b - f a) := by
  let g := fun t z => fderiv ℝ f (line a b t + z) (b - a)
  let γ := fun w : ℝ × ℂ => line a b w.1 + w.2
  have hc : Continuous γ := by unfold γ line; fun_prop
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (ball 0 r))) := by
    rw [Measure.prod_restrict]
    refine IntegrableOn.mono_set ?_ (Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))
    intro w hw
    exact (((h w.1 hw.1 w.2 hw.2).continuousAt_fderiv one_ne_zero).comp (f := γ)
      hc.continuousAt).clm_apply continuousAt_const |>.continuousWithinAt
  have he : scan r a b p = ∫ t in Ioc (0 : ℝ) 1, ∫ z in ball 0 r, g t z := by
    rw [scan_apply]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    exact integral_congr_ae (ae_restrict_of_ae
      ((measurePreserving_add_left volume (line a b t)).quasiMeasurePreserving.ae hp))
  have hv : (∫ z in ball 0 r, ∫ t in Ioc (0 : ℝ) 1, g t z) =
      ∫ z in ball 0 r, f (b + z) - f (a + z) :=
    setIntegral_congr_fun measurableSet_ball fun z hz =>
      path_integral z fun t ht => h t ht z (ball_subset_closedBall hz)
  rw [he, integral_integral_swap hi, hv,
    integral_sub ((hb.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
      ((ha.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall),
    area_mean _ hb, area_mean _ ha, add_zero, add_zero, smul_sub]

end WP.Analysis.PlanarRegularity.Beltrami
