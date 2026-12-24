import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPoincareFluxConservation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The time-integrated Poincaré flux primitive for the original smooth
motion, and its exact spatial exterior derivative. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped Interval

namespace WP.Spectral.RelativeGeodesic

private theorem contDiff_poincarePullbackDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E → ℝ) (a b : E) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hPos : ∀ p, y p ≠ 0) : ContDiff ℝ 1 (poincarePullbackDensity x y a b) := by
  have hX (v : E) : ContDiff ℝ 1 (fun p => fderiv ℝ x p v) :=
    ((contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) x from by simpa only [one_add_one_eq_two] using hx)).2.2).clm_apply contDiff_const
  have hY (v : E) : ContDiff ℝ 1 (fun p => fderiv ℝ y p v) :=
    ((contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) y from by simpa only [one_add_one_eq_two] using hy)).2.2).clm_apply contDiff_const
  exact ((hX a).mul (hY b) |>.sub ((hX b).mul (hY a))).div
    ((hy.of_le (by norm_num)).pow 2) (fun p => pow_ne_zero 2 (hPos p))

/-- Integrate the mixed Poincaré coefficient along isotopy time, keeping an
original parameter point and an original spatial direction fixed. -/
def integratedPoincareFlux
    (x y : ℝ × (ℝ × ℝ) → ℝ) (v : ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, poincarePullbackDensity x y (1,0) (0,v) (t,p)

private theorem contDiff_integratedTime (F : ℝ × (ℝ × ℝ) → ℝ) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, F (t,p)) ∧
      ∀ p v : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => ∫ t in (0 : ℝ)..1, F (t,q)) p v =
        ∫ t in (0 : ℝ)..1, fderiv ℝ F (t,p) (0,v) := by
  let V := ℝ × ℝ
  let i := ContinuousLinearMap.inr ℝ ℝ V
  let D (p : V) (t : ℝ) := (fderiv ℝ F (t,p)).comp i
  let d : V → V →L[ℝ] ℝ := fun p => ∫ t in (0 : ℝ)..1, D p t
  have hD : Continuous (uncurry D) :=
    (hF.continuous_fderiv one_ne_zero |>.comp continuous_swap).clm_comp continuous_const
  have hDc : Continuous d :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hD 0 1
  have hDer (p : V) : HasFDerivAt (fun q : V => ∫ t in (0 : ℝ)..1, F (t,q)) (d p) p := by
    obtain ⟨M,hM⟩ := ((isCompact_closedBall p 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hD.continuousOn
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => M)
      (s := Metric.ball p 1) (Metric.ball_mem_nhds _ zero_lt_one)
    · exact Eventually.of_forall (fun q =>
        hF.continuous.comp (continuous_id.prodMk continuous_const) |>.aestronglyMeasurable)
    · exact (hF.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht q hq => hM (q,t) ⟨Metric.ball_subset_closedBall hq,?_⟩
      rw [uIoc_of_le zero_le_one] at ht
      exact Ioc_subset_Icc_self ht
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t _ q _ => ?_
      exact (hF.differentiable one_ne_zero (t,q)).hasFDerivAt.comp q
        ((hasFDerivAt_const t q).prodMk (hasFDerivAt_id q))
  have hFDer := fun p : V => (hDer p).fderiv
  constructor
  · refine contDiff_one_iff_fderiv.mpr ⟨fun p => (hDer p).differentiableAt,?_⟩
    rwa [funext hFDer]
  · intro p v
    rw [hFDer p]
    have hi : IntervalIntegrable (D p) volume 0 1 :=
      (hD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [ContinuousLinearMap.intervalIntegral_apply hi]
    rfl

/-- On each original planar chart the two time-integrated Poincaré flux
coefficients are continuously differentiable. Their oriented exterior
derivative is exactly the change in physical area density. -/
theorem integrated_poincare_flux_area_change
    (x y : ℝ × (ℝ × ℝ) → ℝ) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hPos : ∀ p, y p ≠ 0) :
    let e₁ : ℝ × ℝ := (1,0)
    let e₂ : ℝ × ℝ := (0,1)
    (∀ v : ℝ × ℝ, ContDiff ℝ 1 (integratedPoincareFlux x y v)) ∧
      ∀ p : ℝ × ℝ,
        poincarePullbackDensity x y (0,e₁) (0,e₂) (1,p) -
            poincarePullbackDensity x y (0,e₁) (0,e₂) (0,p) =
          fderiv ℝ (integratedPoincareFlux x y e₂) p e₁ -
            fderiv ℝ (integratedPoincareFlux x y e₁) p e₂ := by
  let a : ℝ × (ℝ × ℝ) := (0,(1,0))
  let b : ℝ × (ℝ × ℝ) := (0,(0,1))
  let c : ℝ × (ℝ × ℝ) := (1,0)
  let J := poincarePullbackDensity x y a b
  let B := poincarePullbackDensity x y c b
  let A := poincarePullbackDensity x y c a
  have hSmooth (p q : ℝ × (ℝ × ℝ)) : ContDiff ℝ 1 (poincarePullbackDensity x y p q) :=
    contDiff_poincarePullbackDensity x y p q hx hy hPos
  refine ⟨fun v => (contDiff_integratedTime _ (hSmooth c (0,v))).1,?_⟩
  intro p
  change J (1,p) - J (0,p) = fderiv ℝ (fun q => ∫ t in (0 : ℝ)..1, B (t,q)) p (1,0) -
    fderiv ℝ (fun q => ∫ t in (0 : ℝ)..1, A (t,q)) p (0,1)
  rw [(contDiff_integratedTime B (hSmooth c b)).2,(contDiff_integratedTime A (hSmooth c a)).2]
  have hDA : IntervalIntegrable (fun t : ℝ => fderiv ℝ A (t,p) b) volume 0 1 :=
    (((hSmooth c a).continuous_fderiv one_ne_zero |>.comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const).intervalIntegrable _ _
  have hDB : IntervalIntegrable (fun t : ℝ => fderiv ℝ B (t,p) a) volume 0 1 :=
    (((hSmooth c b).continuous_fderiv one_ne_zero |>.comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hDB hDA]
  have hJ (t : ℝ) : HasDerivAt (fun s : ℝ => J (s,p)) (fderiv ℝ J (t,p) c) t := by
    simpa only [J,c,Function.comp_def,id_eq] using
      ((hSmooth a b).differentiable one_ne_zero (t,p)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
  have hEq (t : ℝ) : fderiv ℝ B (t,p) a - fderiv ℝ A (t,p) b =
      deriv (fun s : ℝ => J (s,p)) t := by
    rw [(hJ t).deriv]
    exact (poincare_pullback_density_closed x y (t,p) a b c hx.contDiffAt hy.contDiffAt (hPos _)).symm
  change J (1,p) - J (0,p) = ∫ t in (0 : ℝ)..1,
    fderiv ℝ B (t,p) a - fderiv ℝ A (t,p) b
  simp_rw [hEq]
  exact (intervalIntegral.integral_deriv_eq_sub (fun t _ => (hJ t).differentiableAt)
    (by simpa only [hEq] using hDB.sub hDA)).symm

end WP.Spectral.RelativeGeodesic
