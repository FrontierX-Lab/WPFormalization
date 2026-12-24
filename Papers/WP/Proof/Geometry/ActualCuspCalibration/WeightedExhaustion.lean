import Papers.WP.Proof.Geometry.ActualCuspCalibration.PeriodicTest
import Papers.WP.Proof.Geometry.ActualCuspPartitionArea.CuspArea
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ContDiff ENNReal
namespace WP.V5.Stage1.CuspCalibration
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CompactCalibration WP.V5.Stage1.PeriodicPartition
open WP.V5.Stage1.CuspPartitionArea

/-- The actual weight is finite-valued and its real value is the literal
partition function, with no probability normalization premise. -/
theorem cuspWeight_toReal (P : SL(2,ℝ)) (z : ℍ) :
    (cuspWeight P z).toReal = periodWeight 1 (cuspCoordinates P z).1 :=
  ENNReal.toReal_ofReal (periodWeight_bounds 1 _).1

/-- Dominated exhaustion of a true periodic lift uses its FINITE WEIGHTED
area. Its unweighted area may be infinite. The tests converge to the
partition weight, and hence to the actual quotient area after unfolding. -/
theorem cusp_periodic_bulk_tendsto_weighted_area
    (P : SL(2,ℝ)) (W : Set ℍ)
    (hfinite : (∫⁻ z in W, cuspWeight P z) ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫ z in W,
      periodicCuspTest (n+1 : ℝ) ((P⁻¹ • z : ℍ) : ℂ)) atTop
      (𝓝 ((∫⁻ z in W, cuspWeight P z).toReal)) := by
  have hi : IntegrableOn (fun z => (cuspWeight P z).toReal) W :=
    integrable_toReal_of_lintegral_ne_top (cuspWeight_measurable P).aemeasurable hfinite
  have hc (n : ℕ) : Continuous (fun z : ℍ =>
      periodicCuspTest (n+1 : ℝ) ((P⁻¹ • z : ℍ) : ℂ)) :=
    ((periodicCuspTest_contDiff (n+1 : ℝ) (by positivity)).continuous.comp
      UpperHalfPlane.continuous_coe).comp (continuous_const_smul P⁻¹)
  have hbound (n : ℕ) : ∀ᵐ z ∂volume.restrict W,
      ‖periodicCuspTest (n+1 : ℝ) ((P⁻¹ • z : ℍ) : ℂ)‖ ≤ (cuspWeight P z).toReal := by
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (periodicCuspTest_bounds _ _).1, cuspWeight_toReal]
    exact (periodicCuspTest_bounds _ _).2
  have hlim : ∀ᵐ z ∂volume.restrict W,
      Tendsto (fun n : ℕ => periodicCuspTest (n+1 : ℝ) ((P⁻¹ • z : ℍ) : ℂ)) atTop
        (𝓝 ((cuspWeight P z).toReal)) := by
    apply Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [periodicCuspTest_eventually_weight ((P⁻¹ • z : ℍ) : ℂ)
      (P⁻¹ • z : ℍ).im_pos] with n hn
    rw [hn, cuspWeight_toReal]
    rfl
  have h := tendsto_integral_of_dominated_convergence
    (fun z => (cuspWeight P z).toReal) (fun n => (hc n).measurable.aestronglyMeasurable)
    hi hbound hlim
  have he : (∫ z in W, (cuspWeight P z).toReal) = (∫⁻ z in W, cuspWeight P z).toReal :=
    integral_toReal (cuspWeight_measurable P).aemeasurable
      (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)
  rwa [he] at h

/-- The intrinsic divergence error is still multiplied by the ACTUAL
periodic weight. Finite weighted area alone therefore controls it. -/
theorem cusp_periodic_intrinsic_error_bound
    (P : SL(2,ℝ)) (W : Set ℍ)
    (hfinite : (∫⁻ z in W, cuspWeight P z) ≠ ⊤) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 0 < R →
      IntegrableOn (fun z : ℍ => (P⁻¹ • z : ℍ).im *
        fderiv ℝ (periodicCuspTest R) ((P⁻¹ • z : ℍ) : ℂ) Complex.I) W ∧
      |∫ z in W, (P⁻¹ • z : ℍ).im *
        fderiv ℝ (periodicCuspTest R) ((P⁻¹ • z : ℍ) : ℂ) Complex.I| ≤
        C/R * (∫⁻ z in W, cuspWeight P z).toReal := by
  obtain ⟨C,hC,herr⟩ := periodicCuspTest_error_bound
  have hi : IntegrableOn (fun z => (cuspWeight P z).toReal) W :=
    integrable_toReal_of_lintegral_ne_top (cuspWeight_measurable P).aemeasurable hfinite
  refine ⟨C,hC,fun R hR => ?_⟩
  have hc : Continuous (fun z : ℍ => (P⁻¹ • z : ℍ).im *
      fderiv ℝ (periodicCuspTest R) ((P⁻¹ • z : ℍ) : ℂ) Complex.I) :=
    (UpperHalfPlane.continuous_im.comp (continuous_const_smul P⁻¹)).mul
      ((((periodicCuspTest_contDiff R hR).continuous_fderiv (by simp)).clm_apply
        continuous_const).comp (UpperHalfPlane.continuous_coe.comp (continuous_const_smul P⁻¹)))
  have hb : ∀ᵐ z ∂volume.restrict W,
      ‖(P⁻¹ • z : ℍ).im * fderiv ℝ (periodicCuspTest R) ((P⁻¹ • z : ℍ) : ℂ) Complex.I‖ ≤
        C/R * (cuspWeight P z).toReal := by
    apply Eventually.of_forall
    intro z
    let v : ℍ := P⁻¹ • z
    have hv := herr R hR (v : ℂ) v.im_pos
    have hp : 0 < v.im := v.im_pos
    rw [cuspWeight_toReal]
    change |v.im * fderiv ℝ (periodicCuspTest R) (v : ℂ) Complex.I| ≤ C/R * periodWeight 1 v.re
    rw [abs_mul, abs_of_pos hp]
    change |fderiv ℝ (periodicCuspTest R) (v : ℂ) Complex.I / v.im| ≤
      C/R * (periodWeight 1 v.re / v.im^2) at hv
    rw [abs_div, abs_of_pos hp] at hv
    have hv' := (div_le_iff₀ hp).mp hv
    have hn := mul_le_mul_of_nonneg_left hv' hp.le
    convert hn using 1
    field_simp
  refine ⟨(hi.const_mul (C/R)).mono' hc.measurable.aestronglyMeasurable hb, ?_⟩
  have he : (∫ z in W, (cuspWeight P z).toReal) = (∫⁻ z in W, cuspWeight P z).toReal :=
    integral_toReal (cuspWeight_measurable P).aemeasurable
      (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)
  simpa only [Real.norm_eq_abs, integral_const_mul, he] using
    norm_integral_le_of_norm_le (hi.const_mul (C/R)) hb

/-- The true periodic intrinsic error tends to zero by finite weighted
area and the proved C/R bound. No cap-flux assertion occurs. -/
theorem cusp_periodic_intrinsic_error_tendsto_zero
    (P : SL(2,ℝ)) (W : Set ℍ)
    (hfinite : (∫⁻ z in W, cuspWeight P z) ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫ z in W, (P⁻¹ • z : ℍ).im *
      fderiv ℝ (periodicCuspTest (n+1 : ℝ)) ((P⁻¹ • z : ℍ) : ℂ) Complex.I)
      atTop (𝓝 0) := by
  obtain ⟨C,_,herr⟩ := cusp_periodic_intrinsic_error_bound P W hfinite
  have ht : Tendsto (fun n : ℕ => (n+1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => C/(n+1 : ℝ) * (∫⁻ z in W, cuspWeight P z).toReal)
      atTop (𝓝 0) := by
    have hq : Tendsto (fun n : ℕ => C/(n+1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    simpa only [zero_mul] using hq.mul_const ((∫⁻ z in W, cuspWeight P z).toReal)
  apply squeeze_zero_norm' (Eventually.of_forall fun n => ?_) hlim
  simpa only [Real.norm_eq_abs] using (herr (n+1 : ℝ) (by positivity)).2

/-- The complete intrinsic divergence integrand tends to the finite
weighted area. This is the actual bulk side of periodized GG, with the
same tests and same fixed frame at every cutoff scale. -/
theorem cusp_periodic_divergence_tendsto_weighted_area
    (P : SL(2,ℝ)) (W : Set ℍ)
    (hfinite : (∫⁻ z in W, cuspWeight P z) ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫ z in W,
      periodicCuspTest (n+1 : ℝ) ((P⁻¹ • z : ℍ) : ℂ) -
        (P⁻¹ • z : ℍ).im *
          fderiv ℝ (periodicCuspTest (n+1 : ℝ)) ((P⁻¹ • z : ℍ) : ℂ) Complex.I)
      atTop (𝓝 ((∫⁻ z in W, cuspWeight P z).toReal)) := by
  have hi : IntegrableOn (fun z => (cuspWeight P z).toReal) W :=
    integrable_toReal_of_lintegral_ne_top (cuspWeight_measurable P).aemeasurable hfinite
  have hmain (n : ℕ) : IntegrableOn (fun z : ℍ =>
      periodicCuspTest (n+1 : ℝ) ((P⁻¹ • z : ℍ) : ℂ)) W := by
    apply hi.mono'
    · exact (((periodicCuspTest_contDiff (n+1 : ℝ) (by positivity)).continuous.comp
        UpperHalfPlane.continuous_coe).comp (continuous_const_smul P⁻¹)).measurable.aestronglyMeasurable
    · apply Eventually.of_forall
      intro z
      rw [Real.norm_eq_abs, abs_of_nonneg (periodicCuspTest_bounds _ _).1, cuspWeight_toReal]
      exact (periodicCuspTest_bounds _ _).2
  obtain ⟨_C,_hC,herr⟩ := cusp_periodic_intrinsic_error_bound P W hfinite
  have heq : (fun n : ℕ => ∫ z in W,
      periodicCuspTest (n+1 : ℝ) ((P⁻¹ • z : ℍ) : ℂ) -
        (P⁻¹ • z : ℍ).im *
          fderiv ℝ (periodicCuspTest (n+1 : ℝ)) ((P⁻¹ • z : ℍ) : ℂ) Complex.I) =
      (fun n : ℕ => (∫ z in W, periodicCuspTest (n+1 : ℝ) ((P⁻¹ • z : ℍ) : ℂ)) -
        (∫ z in W, (P⁻¹ • z : ℍ).im *
          fderiv ℝ (periodicCuspTest (n+1 : ℝ)) ((P⁻¹ • z : ℍ) : ℂ) Complex.I)) := by
    funext n
    exact integral_sub (hmain n) (herr (n+1 : ℝ) (by positivity)).1
  rw [heq]
  simpa only [sub_zero] using
    (cusp_periodic_bulk_tendsto_weighted_area P W hfinite).sub
      (cusp_periodic_intrinsic_error_tendsto_zero P W hfinite)

end WP.V5.Stage1.CuspCalibration
