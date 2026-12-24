import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualAngularRegularizationCalculus
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualConvolutionPrimitive
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualStationaryMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticClosure.ActualBesselBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue

/-! The smooth cotangent corrector numerator solves the original
Volterra equation for the actual stationary angular transitions. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped Topology

namespace WP.V5.Brownian.StationaryAnalytic

open WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

/-- The literal product of the original harmonic function with the smooth
regularization of the original cotangent reward. -/
def actualRegularizedAngularReward (ε t : ℝ) : ℝ := H t * actualRegularizedCotangent ε t

/-- The numerator of the regularized corrector on the original angular
interval. Its two endpoint values are zero. -/
def actualRegularizedPoissonNumerator (ε t : ℝ) : ℝ :=
  -(∫ u in 0..t, H (t-u) * actualRegularizedAngularReward ε u)

private theorem actual_regularizedAngularReward_derivative {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (actualRegularizedAngularReward ε)
      ((deriv H t) * actualRegularizedCotangent ε t +
        H t * actualRegularizedCotangentDeriv ε t) t := by
  have hH := actual_H_hasDerivAt t
  change HasDerivAt (H * actualRegularizedCotangent ε) _ t
  rw [hH.deriv]
  exact hH.mul (hasDerivAt_actualRegularizedCotangent hε t)

private theorem actualAngularH_zero : H 0 = 1 := by
  rw [← criticalH_eq_native, WP.V5.BC.criticalH_zero]

private theorem actual_H_deriv_eq_HF_convolution {t : ℝ} (ht : 0 ≤ t) :
    deriv H t = -2 * ∫ u in 0..t, Fcrit (t-u) * H u := by
  have he : (∫ u in 0..t, Fcrit (t-u) * H u) = ∫ u in 0..t, H u * Fcrit (t-u) := by
    apply intervalIntegral.integral_congr
    intro u _
    exact mul_comm _ _
  rw [he, actual_HF_convolution t ht, (actual_H_hasDerivAt t).deriv, mul_assoc]

theorem actualRegularizedAngularReward_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (actualRegularizedAngularReward ε) :=
  actual_H_continuous.mul (continuous_actualRegularizedCotangent hε)

theorem actualRegularizedPoissonNumerator_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (actualRegularizedPoissonNumerator ε) := by
  unfold actualRegularizedPoissonNumerator
  apply Continuous.neg
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := 0) ?_ continuous_id
  exact (actual_H_continuous.comp (continuous_fst.sub continuous_snd)).mul
    ((actualRegularizedAngularReward_continuous hε).comp continuous_snd)

/-- The exact regularized Volterra derivative on the original angular
domain. All functions and coefficients belong to the actual spine law. -/
theorem actualRegularizedPoissonNumerator_hasDerivAt {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (actualRegularizedPoissonNumerator ε)
      (-actualRegularizedAngularReward ε t -
        2 * (∫ y in 0..t, Fcrit (t-y) * actualRegularizedPoissonNumerator ε y)) t := by
  have hH := fun t : ℝ => (actual_H_hasDerivAt t)
  have hH' (t : ℝ) : HasDerivAt H (deriv H t) t := by rw [(hH t).deriv]; exact hH t
  have hContH : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
  have hC := continuous_actualRegularizedCotangent hε
  have hC' := continuous_actualRegularizedCotangentDeriv hε
  have hB : Continuous (actualRegularizedAngularReward ε) := hContH.mul hC
  have hB' : Continuous (fun t => (deriv H t)*actualRegularizedCotangent ε t +
      H t*actualRegularizedCotangentDeriv ε t) :=
    (actual_H_deriv_continuous.mul hC).add (hContH.mul hC')
  have h := (actual_intervalConvolution_hasDerivAt_first hContH hB
    actual_H_deriv_continuous hB' hH' (actual_regularizedAngularReward_derivative hε) t).neg
  have hInt :
      (∫ u in 0..t, deriv H (t-u) * actualRegularizedAngularReward ε u) =
        2 * ∫ y in 0..t, Fcrit (t-y) * actualRegularizedPoissonNumerator ε y := by
    calc
      _ = -2 * (∫ u in 0..t, (∫ w in 0..t-u, Fcrit (t-u-w)*H w) *
          actualRegularizedAngularReward ε u) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le ht] at hu
        change deriv H (t - u) * actualRegularizedAngularReward ε u =
          -2 * ((∫ w in 0..t - u, Fcrit (t - u - w) * H w) *
            actualRegularizedAngularReward ε u)
        rw [actual_H_deriv_eq_HF_convolution (sub_nonneg.mpr hu.2)]
        ring
      _ = -2 * (∫ y in 0..t, Fcrit (t-y) *
            (∫ u in 0..y, H (y-u)*actualRegularizedAngularReward ε u)) := by
        rw [actual_intervalConvolution_assoc actual_Fcrit_continuous hContH hB ht]
      _ = _ := by
        simp_rw [actualRegularizedPoissonNumerator, mul_neg, intervalIntegral.integral_neg]
        ring
  rw [actualAngularH_zero, one_mul, hInt] at h
  convert h using 1
  · rfl
  · ring

theorem actualRegularizedPoissonNumerator_zero (ε : ℝ) :
    actualRegularizedPoissonNumerator ε 0 = 0 := by simp [actualRegularizedPoissonNumerator]

theorem actualRegularizedPoissonNumerator_pi (ε : ℝ) :
    actualRegularizedPoissonNumerator ε Real.pi = 0 := by
  let f (u : ℝ) := H (Real.pi-u)*H u*actualRegularizedCotangent ε u
  have hReflect (u : ℝ) : f (Real.pi-u) = -f u := by
    simp only [f, sub_sub_cancel, actualRegularizedCotangent_reflect]
    ring
  have h := intervalIntegral.integral_comp_sub_left f Real.pi (a := 0) (b := Real.pi)
  simp only [sub_self, sub_zero, hReflect, intervalIntegral.integral_neg] at h
  have hZero : (∫ u in 0..Real.pi, f u) = 0 := by linarith
  unfold actualRegularizedPoissonNumerator actualRegularizedAngularReward
  rw [show (fun u => H (Real.pi-u)*(H u*actualRegularizedCotangent ε u)) = f by
    funext u; unfold f; ring]
  rw [hZero, neg_zero]

/-- The literal angular corrector uses the original harmonic function. -/
def actualRegularizedPoissonRatio (ε t : ℝ) : ℝ := actualRegularizedPoissonNumerator ε t / H t

theorem measurable_actualRegularizedPoissonRatio {ε : ℝ} (hε : 0 < ε) :
    Measurable (actualRegularizedPoissonRatio ε) :=
  (actualRegularizedPoissonNumerator_continuous hε).measurable.div actual_H_continuous.measurable

theorem actualRegularizedPoissonNumerator_deriv_continuousOn {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (deriv (actualRegularizedPoissonNumerator ε)) (Ici 0) := by
  have h : Continuous (fun t =>
      ∫ y in 0..t, Fcrit (t-y) * actualRegularizedPoissonNumerator ε y) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := 0) ?_ continuous_id
    exact (actual_Fcrit_continuous.comp (continuous_fst.sub continuous_snd)).mul
      ((actualRegularizedPoissonNumerator_continuous hε).comp continuous_snd)
  apply ((actualRegularizedAngularReward_continuous hε).neg.sub (h.const_mul 2)).continuousOn.congr
  intro t ht
  exact (actualRegularizedPoissonNumerator_hasDerivAt hε ht).deriv

/-- The numerator vanishes at the same endpoint as `H`, and dividing by
`H` leaves a bounded correction on the full original type space. -/
theorem actualRegularizedPoissonRatio_bounded {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 Real.pi, |actualRegularizedPoissonRatio ε t| ≤ C := by
  obtain ⟨c, _, hc, _, hLower⟩ := actual_H_linear_boundary_bounds_closed
  have hDeriv := (actualRegularizedPoissonNumerator_deriv_continuousOn hε).mono
    (show Icc (0 : ℝ) Real.pi ⊆ Ici 0 from fun _ h => h.1)
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) Real.pi)).bddAbove_image hDeriv.norm
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) Real.pi) :
      ‖deriv (actualRegularizedPoissonNumerator ε) t‖ ≤ M := hM ⟨t,ht,rfl⟩
  have hNonneg : 0 ≤ M := (norm_nonneg _).trans (hB 0 ⟨le_rfl,Real.pi_pos.le⟩)
  refine ⟨M/c,div_nonneg hNonneg hc.le,?_⟩
  intro t ht
  have hPos : 0 < H t := criticalH_native_pos t ht
  have hDist : 0 ≤ Real.pi-t := sub_nonneg.mpr ht.2.le
  have hDiff := (convex_Icc (0 : ℝ) Real.pi).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (actualRegularizedPoissonNumerator_hasDerivAt hε hu.1).differentiableAt)
    hB (show t ∈ Icc (0 : ℝ) Real.pi from ⟨ht.1,ht.2.le⟩)
    (show Real.pi ∈ Icc (0 : ℝ) Real.pi from ⟨Real.pi_pos.le,le_rfl⟩)
  rw [actualRegularizedPoissonNumerator_pi,zero_sub,norm_neg,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hDist] at hDiff
  rw [actualRegularizedPoissonRatio,abs_div,abs_of_pos hPos]
  apply (div_le_iff₀ hPos).mpr
  calc
    _ ≤ M*(Real.pi-t) := hDiff
    _ = (M/c)*(c*(Real.pi-t)) := by rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
    _ ≤ (M/c)*H t := mul_le_mul_of_nonneg_left (hLower t ⟨ht.1,ht.2.le⟩).1
      (div_nonneg hNonneg hc.le)

/-- Averaging the residual conditional square over the true reflected
stationary derivative removes its outer angular integral. -/
theorem actual_reflected_H_deriv_tail_integral {F : ℝ → ℝ} (hF : Continuous F) :
    (∫ x in 0..Real.pi, -(deriv H (Real.pi-x))*(∫ s in x..Real.pi, F s)) =
      ∫ x in 0..Real.pi, H (Real.pi-x)*F x := by
  let L : ℝ → ℝ := fun x => H (Real.pi-x)
  let L' : ℝ → ℝ := fun x => -(deriv H (Real.pi-x))
  let T : ℝ → ℝ := fun x => ∫ s in x..Real.pi, F s
  have hL (x : ℝ) : HasDerivAt L (L' x) x := by
    have hArg : HasDerivAt (fun t : ℝ => Real.pi-t) (-1) x := by
      convert (hasDerivAt_const x Real.pi).sub (hasDerivAt_id x) using 1
      · rfl
      · ring
    have hHx : HasDerivAt H (deriv H (Real.pi - x)) (Real.pi - x) := by
      rw [(actual_H_hasDerivAt (Real.pi - x)).deriv]
      exact actual_H_hasDerivAt (Real.pi - x)
    have h := hHx.comp x hArg
    rw [mul_neg, mul_one] at h
    exact h
  have hT (x : ℝ) : HasDerivAt T (-F x) x :=
    intervalIntegral.integral_hasDerivAt_left (hF.intervalIntegrable _ _)
      hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hLi : Continuous L' :=
    (actual_H_deriv_continuous.comp (continuous_const.sub continuous_id)).neg
  have hLc : Continuous L := actual_H_continuous.comp (continuous_const.sub continuous_id)
  have hTc : Continuous T := continuous_iff_continuousAt.mpr fun x => (hT x).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := Real.pi) (fun x _ => (hL x).mul (hT x))
    (((hLi.mul hTc).add (hLc.mul hF.neg)).intervalIntegrable 0 Real.pi)
  change (∫ x in 0..Real.pi, L' x*T x+L x*(-F x)) = L Real.pi*T Real.pi-L 0*T 0 at h
  have hEndpoints : L Real.pi*T Real.pi-L 0*T 0 = 0 := by
    simp only [L,T,intervalIntegral.integral_same,mul_zero,sub_zero,actual_H_pi_zero,zero_mul]
  have hLeft : IntervalIntegrable (fun x => L' x * T x) volume 0 Real.pi :=
    (hLi.mul hTc).intervalIntegrable _ _
  have hRight : IntervalIntegrable (fun x => L x * -F x) volume 0 Real.pi :=
    (hLc.mul hF.neg).intervalIntegrable _ _
  rw [hEndpoints, intervalIntegral.integral_add hLeft hRight] at h
  simp only [L',L,T,mul_neg,intervalIntegral.integral_neg] at h
  linarith only [h]

end WP.V5.Brownian.StationaryAnalytic
