import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourZeroValue
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourPicardFuchs

/-! The genuine upper-imaginary quadratic model with its checked principal-log primitive. -/
noncomputable section
namespace WP.Analysis.PainleveReciprocalRenormalization
open Complex Set Filter MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open scoped Topology

def quadraticEnergy (t u : ℝ) : ℂ := (u : ℂ) ^ 2 + (t : ℂ) * I
def quadraticRoot (t u : ℝ) : ℂ := sqrt (quadraticEnergy t u)
def quadraticReciprocal (t u : ℝ) : ℂ := 1 / (-quadraticRoot t u)
def quadraticLogPrimitive (t u : ℝ) : ℂ := -log ((u : ℂ) + quadraticRoot t u)
def quadraticIntegral (t : ℝ) : ℂ := ∫ u : ℝ in (-1 : ℝ)..1, quadraticReciprocal t u

lemma quadraticEnergy_im (t u : ℝ) : (quadraticEnergy t u).im = t := by
  simp [quadraticEnergy, pow_succ, Complex.mul_im]

lemma quadraticRoot_square (t u : ℝ) : quadraticRoot t u ^ 2 = quadraticEnergy t u :=
  lowerSqrt_square _

lemma quadraticRoot_im_pos {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 < (quadraticRoot t u).im :=
  lowerSqrt_im_pos_of_im_pos (by rw [quadraticEnergy_im]; exact ht)

lemma quadraticRoot_re_gt_abs {t : ℝ} (ht : 0 < t) (u : ℝ) :
    |u| < (quadraticRoot t u).re := by
  have he := congrArg Complex.re (quadraticRoot_square t u)
  simp only [pow_two, quadraticEnergy, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero] at he
  have hR := lowerSqrt_re_nonneg (quadraticEnergy t u)
  have hI := quadraticRoot_im_pos ht u
  change 0 ≤ (quadraticRoot t u).re at hR
  nlinarith [sq_abs u, abs_nonneg u, sq_pos_of_pos hI]

lemma quadraticRoot_ne_zero {t : ℝ} (ht : 0 < t) (u : ℝ) : quadraticRoot t u ≠ 0 := by
  intro he
  have hp := quadraticRoot_im_pos ht u
  rw [he, zero_im] at hp
  linarith

lemma quadraticLogArgument_re_pos {t : ℝ} (ht : 0 < t) (u : ℝ) :
    0 < ((u : ℂ) + quadraticRoot t u).re := by
  simp only [Complex.add_re, Complex.ofReal_re]
  linarith [quadraticRoot_re_gt_abs ht u, neg_le_abs u]

lemma quadraticRoot_hasDerivAt {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (quadraticRoot t) ((u : ℂ) / quadraticRoot t u) u := by
  have hE : HasDerivAt (quadraticEnergy t) (2 * (u : ℂ)) u := by
    convert (((hasDerivAt_id (u : ℂ)).pow 2).add_const ((t : ℂ) * I)).comp_ofReal using 1
    · rfl
    · norm_num
  have hsl : quadraticEnergy t u ∈ slitPlane :=
    Or.inr (by rw [quadraticEnergy_im]; exact ht.ne')
  have hsqrt : DifferentiableAt ℝ Complex.sqrt (quadraticEnergy t u) :=
    (Complex.differentiableAt_sqrt hsl).restrictScalars ℝ
  have hd : DifferentiableAt ℝ (quadraticRoot t) u := by
    convert hsqrt.comp u (f := quadraticEnergy t) hE.differentiableAt using 1
    rfl
  have he := (hd.hasDerivAt.pow 2).unique
    (hE.congr_of_eventuallyEq (Eventually.of_forall (quadraticRoot_square t)))
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at he
  have hh : deriv (quadraticRoot t) u = (u : ℂ) / quadraticRoot t u := by
    apply (eq_div_iff (quadraticRoot_ne_zero ht u)).mpr
    linear_combination he / 2
  rw [← hh]
  exact hd.hasDerivAt

lemma quadraticLogPrimitive_hasDerivAt {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (quadraticLogPrimitive t) (quadraticReciprocal t u) u := by
  have hu : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 u := (hasDerivAt_id (u : ℂ)).comp_ofReal
  have hr := quadraticRoot_hasDerivAt ht u
  have ha := quadraticLogArgument_re_pos ht u
  have hn : (u : ℂ) + quadraticRoot t u ≠ 0 := by
    intro he
    rw [he, zero_re] at ha
    linarith
  have hh := ((hu.add hr).clog_real (Or.inl ha)).neg
  convert hh using 1
  · rfl
  · dsimp [quadraticReciprocal]
    field_simp [quadraticRoot_ne_zero ht u, hn]
    ring

lemma quadraticReciprocal_continuous {t : ℝ} (ht : 0 < t) : Continuous (quadraticReciprocal t) :=
  continuous_const.div ((continuous_iff_continuousAt.mpr
    (fun u => (quadraticRoot_hasDerivAt ht u).continuousAt)).neg)
      (fun u => neg_ne_zero.mpr (quadraticRoot_ne_zero ht u))

lemma quadraticRoot_neg_one (t : ℝ) : quadraticRoot t (-1) = quadraticRoot t 1 := by
  norm_num [quadraticRoot, quadraticEnergy]

/-- Both factors are genuinely in the first quadrant; no log-product cut is omitted. -/
lemma quadratic_log_product {t : ℝ} (ht : 0 < t) :
    log ((t : ℂ) * I) = log (-1 + quadraticRoot t 1) + log (1 + quadraticRoot t 1) := by
  have hR := quadraticRoot_re_gt_abs ht 1
  norm_num only [abs_one] at hR
  have hI := quadraticRoot_im_pos ht 1
  have hA : 0 < (-1 + quadraticRoot t 1).re := by simp only [Complex.add_re]; norm_num; linarith
  have hB : 0 < (1 + quadraticRoot t 1).re := by simp only [Complex.add_re]; norm_num; linarith
  have hAn : (-1 + quadraticRoot t 1) ≠ 0 := by
    intro he; rw [he, zero_re] at hA; linarith
  have hBn : (1 + quadraticRoot t 1) ≠ 0 := by
    intro he; rw [he, zero_re] at hB; linarith
  have hAa : 0 ≤ arg (-1 + quadraticRoot t 1) := arg_nonneg_iff.mpr (by simpa using hI.le)
  have hBa : 0 ≤ arg (1 + quadraticRoot t 1) := arg_nonneg_iff.mpr (by simpa using hI.le)
  have hAl := arg_lt_pi_div_two_iff.mpr (Or.inl hA)
  have hBl := arg_lt_pi_div_two_iff.mpr (Or.inl hB)
  have hlog := (log_mul_eq_add_log_iff hAn hBn).mpr
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hp : (-1 + quadraticRoot t 1) * (1 + quadraticRoot t 1) = (t : ℂ) * I := by
    have he := quadraticRoot_square t 1
    norm_num [quadraticEnergy] at he
    linear_combination he
  rwa [hp] at hlog

theorem quadraticIntegral_eq {t : ℝ} (ht : 0 < t) :
    quadraticIntegral t = log ((t : ℂ) * I) - 2 * log (1 + quadraticRoot t 1) := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => quadraticLogPrimitive_hasDerivAt ht u)
    ((quadraticReciprocal_continuous ht).intervalIntegrable (-1) 1)
  change quadraticIntegral t = _ at hh
  rw [hh]
  simp only [quadraticLogPrimitive, Complex.ofReal_one, Complex.ofReal_neg, quadraticRoot_neg_one]
  rw [quadratic_log_product ht]
  ring

theorem quadratic_renormalized_limit :
    Tendsto (fun t : ℝ => quadraticIntegral t - log ((t : ℂ) * I)) (𝓝[>] (0 : ℝ))
      (𝓝 ((-2 : ℂ) * (Real.log 2 : ℂ))) := by
  have hE : Tendsto (fun t : ℝ => quadraticEnergy t 1) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    have hc : Continuous (fun t : ℝ => quadraticEnergy t 1) := by
      unfold quadraticEnergy
      fun_prop
    simpa [quadraticEnergy] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun t : ℝ => quadraticRoot t 1) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa [quadraticRoot, Function.comp_def] using
      (Complex.continuousAt_sqrt (Or.inl (by norm_num : (0 : ℝ) ≤ (1 : ℂ).re))).tendsto.comp hE
  have hC : Tendsto (fun _ : ℝ => (1 : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) :=
    tendsto_const_nhds
  have hArg : Tendsto (fun t : ℝ => 1 + quadraticRoot t 1)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 : ℂ)) := by
    have he : (1 : ℂ) + 1 = (2 : ℂ) := by norm_num
    rw [← he]
    exact hC.add hR
  have hL := hArg.clog (Or.inl (by norm_num : (0 : ℝ) < (2 : ℂ).re))
  have hp : log (2 : ℂ) = (Real.log 2 : ℂ) := (Complex.ofReal_log (by norm_num)).symm
  have hlimit : Tendsto (fun t : ℝ => (-2 : ℂ) * log (1 + quadraticRoot t 1))
      (𝓝[>] (0 : ℝ)) (𝓝 ((-2 : ℂ) * (Real.log 2 : ℂ))) := by
    simpa only [hp] using hL.const_mul (-2 : ℂ)
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [quadraticIntegral_eq ht]
  ring

lemma imaginary_energy_log {t : ℝ} (ht : 0 < t) :
    log ((t : ℂ) * I) = (Real.log t : ℂ) + (Real.pi : ℂ) / 2 * I := by
  rw [Complex.log_ofReal_mul ht I_ne_zero, Complex.log_I]

end WP.Analysis.PainleveReciprocalRenormalization
