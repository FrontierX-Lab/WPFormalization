import Papers.WP.Proof.Coefficients.V5SimpleWaistBounds.Repetition

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.SimpleWaist
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows
open scoped Topology

lemma logarithmic_cutoff_monotone (L d : ℝ) (hL : 0<L) (hLd : L≤d) (hd : d≤1) :
    L*(1+|Real.log L|)≤d*(1+|Real.log d|) := by
  have hdp : 0<d := hL.trans_le hLd
  have hlogL : Real.log L≤0 := Real.log_nonpos hL.le (hLd.trans hd)
  have hlogd : Real.log d≤0 := Real.log_nonpos hdp.le hd
  rw [abs_of_nonpos hlogL,abs_of_nonpos hlogd]
  have hh := Real.log_le_sub_one_of_pos (div_pos hdp hL)
  rw [Real.log_div hdp.ne' hL.ne'] at hh
  have hm := mul_le_mul_of_nonneg_left hh hL.le
  have he : L*(d/L-1)=d-L := by field_simp
  rw [he] at hm
  nlinarith only [hm,mul_nonneg (sub_nonneg.mpr hLd) (neg_nonneg.mpr hlogd)]

lemma waist_integrand_measurable (H : ℝ→ℝ) (hH : Measurable H) :
    Measurable (fun L : ℝ => L*|simpleWaistWeight H L|) := by
  have hterm (m : ℕ) : Measurable (fun L : ℝ =>
      L*H (((m:ℝ)+1)*L)/Real.sinh (((m:ℝ)+1)*L/2)) := by fun_prop
  have hh : Measurable (simpleWaistWeight H) := Measurable.tsum hterm
  exact measurable_id.mul hh.abs

theorem simple_waist_integrated_cutoff_proof (H : ℝ→ℝ)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) H) (hsupport : HasCompactSupport H)
    (heven : ∀ x : ℝ,H (-x)=H x) :
    ∃ C : ℝ,0<C ∧ ∀ d∈Ioc (0:ℝ) 1,
      (∫ L in (0:ℝ)..d,L*|simpleWaistWeight H L|)≤C*d^2*(1+|Real.log d|) := by
  obtain ⟨C,hC,hbound⟩ := simple_waist_logarithmic_bound_proof H hsmooth hsupport heven
  refine ⟨C,hC,?_⟩
  intro d hd
  let B : ℝ := C*d*(1+|Real.log d|)
  have hupper (L : ℝ) (hL : L∈Icc (0:ℝ) d) : L*|simpleWaistWeight H L|≤B := by
    by_cases hz : L=0
    · subst L
      simp only [zero_mul]
      exact mul_nonneg (mul_nonneg hC.le hd.1.le) (by positivity)
    · have hLp : 0<L := lt_of_le_of_ne hL.1 (Ne.symm hz)
      calc
        _≤L*(C*(1+|Real.log L|)) := mul_le_mul_of_nonneg_left (hbound L ⟨hLp,hL.2.trans hd.2⟩) hL.1
        _=C*(L*(1+|Real.log L|)) := by ring
        _≤C*(d*(1+|Real.log d|)) := mul_le_mul_of_nonneg_left (logarithmic_cutoff_monotone L d hLp hL.2 hd.2) hC.le
        _=B := by dsimp only [B];ring
  have hmeas : AEStronglyMeasurable (fun L : ℝ => L*|simpleWaistWeight H L|) (volume.restrict (uIoc (0:ℝ) d)) :=
    (waist_integrand_measurable H hsmooth.continuous.measurable).aestronglyMeasurable
  have hint : IntervalIntegrable (fun L : ℝ => L*|simpleWaistWeight H L|) volume 0 d :=
    (intervalIntegrable_const (c:=B)).mono_fun' hmeas (by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with L hL
      have hLd : L∈Icc (0:ℝ) d := by
        rw [uIoc_of_le hd.1.le] at hL
        exact ⟨hL.1.le,hL.2⟩
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hLd.1 (abs_nonneg _))]
      exact hupper L hLd)
  have hh := intervalIntegral.integral_mono_on hd.1.le hint
    (intervalIntegrable_const (c:=B)) hupper
  calc
    _≤∫ _L in (0:ℝ)..d,B := hh
    _=C*d^2*(1+|Real.log d|) := by rw [intervalIntegral.integral_const];dsimp only [B];simp only [sub_zero,smul_eq_mul];ring

end WP.V5.CoefficientsVolume.SimpleWaist
