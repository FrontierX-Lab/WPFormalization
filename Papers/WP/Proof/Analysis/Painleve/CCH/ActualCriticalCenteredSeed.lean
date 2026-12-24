import Papers.WP.Proof.Analysis.Painleve.CCH.CriticalWeightedRootKernel
import Papers.WP.Proof.Analysis.Painleve.CCH.CenteredCriticalPieceVolterra
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualPositiveThreePiecePrefix
import Papers.WP.Proof.Analysis.Painleve.CCH.PositiveLongPartialEntranceMargin

/-! The centered primitive must change sign after the actual zero crossing.
The original I0 and gap are reused from the frozen long-partial producer. -/
noncomputable section
namespace WP.Analysis.PainleveCriticalSegment
open Complex Set Filter Metric MeasureTheory
open PainlevePositivePrefix PainleveNativeElliptic PainleveNativeLowerContour
open PainleveOriginalContour
open scoped Topology

def criticalPhi0 : ℂ := -12 / 5
def criticalAux (t : ℝ) : ℂ := sqrt (criticalCoordinate t + 3)
def criticalH (t : ℝ) : ℂ := lowerDegeneratePrimitive (criticalCoordinate t) (criticalAux t)
def criticalG (t : ℝ) : ℂ := if t ≤ 1 / 4 then criticalH t else 2 * criticalPhi0 - criticalH t
def criticalI0 : ℂ := positiveLongPartial false 0 3 (1 / 4)
def criticalSigma (x s : ℂ) : ℂ := s - 2 * criticalI0 / x
def criticalEnergyProfile (x : ℂ) (t : ℝ) : ℂ := -2 * (criticalG t - criticalPhi0) / x

lemma criticalCoordinate_long (t : ℝ) :
    criticalCoordinate t = PainleveLongPartial.prefixU 3 t := by
  rw [PainleveLongPartial.prefixU_three]
  simp [criticalCoordinate, criticalA]

lemma criticalH_long (t : ℝ) : criticalH t = PainleveLongPartial.prefixPrimitive 3 t := by
  rw [criticalH, PainleveLongPartial.prefixPrimitive, PainleveLongPartial.zeroAux_three,
    ← criticalCoordinate_long]
  rfl

lemma criticalH_quarter : criticalH (1 / 4) = criticalPhi0 := by
  rw [criticalH_long, PainleveLongPartial.prefixPrimitive_critical]
  rfl

lemma criticalI0_value : criticalI0 = (-12 + 4 * (Real.sqrt 3 : ℂ) * I) / 5 :=
  PainleveLongPartial.positiveLongPartial_zero_critical

lemma criticalI0_gap : PainleveEntranceEnergy.entranceEnergyCoefficient - 2 * criticalI0 = 48 / 5 :=
  PainleveLongPartial.positiveLongPartial_critical_gap

lemma criticalAux_square (t : ℝ) : criticalAux t ^ 2 = criticalCoordinate t + 3 :=
  lowerSqrt_square _

lemma criticalAux_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : criticalAux t ≠ 0 := by
  intro he
  have hh := congrArg Complex.re (criticalAux_square t)
  rw [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
  norm_num [criticalCoordinate] at hh
  linarith [(criticalA_mem ht).1]

lemma criticalAux_hasDerivAt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt criticalAux (criticalVelocity / (2 * criticalAux t)) t := by
  have hs : criticalCoordinate t + 3 ∈ slitPlane := Or.inl (by
    simp only [Complex.add_re]
    simp only [criticalCoordinate, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.one_re, Complex.I_re, zero_mul, sub_zero]
    norm_num at *
    linarith [(criticalA_mem ht).1])
  have hd := (((Complex.differentiableAt_sqrt hs).restrictScalars ℝ).comp t
    ((criticalCoordinate_hasDerivAt t).differentiableAt.add_const 3)).hasDerivAt
  have he := (hd.pow 2).unique
    (((criticalCoordinate_hasDerivAt t).add_const 3).congr_of_eventuallyEq
      (Eventually.of_forall criticalAux_square))
  apply hd.congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) (criticalAux_ne_zero ht))).mpr
  simpa only [criticalAux, Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    mul_assoc, mul_left_comm, mul_comm] using he

lemma criticalH_hasDerivAt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt criticalH ((criticalCoordinate t * criticalAux t / (Real.sqrt 3 : ℂ)) *
      criticalVelocity) t :=
  lowerDegeneratePrimitive_hasDerivAt (criticalCoordinate_hasDerivAt t)
    (criticalAux_hasDerivAt ht) (criticalAux_square t) (criticalAux_ne_zero ht)

lemma critical_zero_root_before {t : ℝ} (ht : t ≤ 1 / 4) :
    criticalReferenceRoot 0 t = criticalCoordinate t * criticalAux t / (Real.sqrt 3 : ℂ) := by
  apply PainleveLongPartial.right_wedge_root
  · simp only [criticalCoordinate, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.one_im, Complex.I_im, zero_add, mul_one, zero_mul, add_zero]
    dsimp [criticalA]
    linarith
  · simp [criticalCoordinate]

/-- The principal root changes sign on the second half of the critical line.
This statement is proved from the actual square-root quadrant, not continuation
of the earlier R/u formula through zero. -/
lemma critical_zero_root_after {t : ℝ} (ht : 1 / 4 < t) (ht1 : t ≤ 1) :
    criticalReferenceRoot 0 t = -(criticalCoordinate t * criticalAux t / (Real.sqrt 3 : ℂ)) := by
  have ha : criticalA t < 0 := by dsimp [criticalA]; linarith
  have hal : -1 ≤ criticalA t := (criticalA_mem ⟨by linarith, ht1⟩).1
  have hvre : 0 ≤ (criticalAux t).re := lowerSqrt_re_nonneg _
  have hvim : (criticalAux t).im ≤ 0 := by
    change ((criticalCoordinate t + 3) ^ (2⁻¹ : ℂ)).im ≤ 0
    rw [Complex.cpow_inv_two_im_eq_neg_sqrt (by simpa [criticalCoordinate] using ha)]
    exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  have hsq := congrArg Complex.re (criticalAux_square t)
  simp only [pow_two, Complex.mul_re, Complex.add_re] at hsq
  simp only [criticalCoordinate, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.one_re, Complex.I_re, zero_mul, sub_zero] at hsq
  norm_num at hsq
  have hdiff : -(criticalAux t).im ≤ (criticalAux t).re := by
    nlinarith [sq_nonneg ((criticalAux t).re + (criticalAux t).im)]
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hw : (-(criticalCoordinate t * criticalAux t / (Real.sqrt 3 : ℂ))) ^ 2 =
      nativeCubic (criticalCoordinate t) 0 := by
    rw [neg_sq, div_pow, mul_pow, criticalAux_square, hs]
    unfold nativeCubic
    ring
  have hr : 0 ≤ (-(criticalCoordinate t * criticalAux t / (Real.sqrt 3 : ℂ))).re := by
    rw [Complex.neg_re, Complex.div_ofReal_re, Complex.mul_re]
    simp only [criticalCoordinate, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]
    norm_num only [add_zero, zero_add, mul_one, mul_zero, zero_mul, sub_zero]
    apply neg_nonneg.mpr
    apply div_nonpos_of_nonpos_of_nonneg _ hsp.le
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha.le hvre,
      mul_nonneg_of_nonpos_of_nonpos ha.le hvim]
  have hi : 0 ≤ (-(criticalCoordinate t * criticalAux t / (Real.sqrt 3 : ℂ))).im := by
    rw [Complex.neg_im, Complex.div_ofReal_im, Complex.mul_im]
    simp only [criticalCoordinate, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]
    norm_num only [add_zero, zero_add, mul_one, mul_zero, zero_mul, sub_zero]
    apply neg_nonneg.mpr
    apply div_nonpos_of_nonpos_of_nonneg _ hsp.le
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha.le (by linarith :
      0 ≤ (criticalAux t).re + (criticalAux t).im)]
  rw [criticalReferenceRoot, ← hw]
  exact lowerSqrt_square_upper_quadrant hr hi

lemma hasDerivAt_glue_le {f g : ℝ → ℂ} {q : ℝ} {v : ℂ}
    (hf : HasDerivAt f v q) (hg : HasDerivAt g v q) (he : f q = g q) :
    HasDerivAt (fun t => if t ≤ q then f t else g t) v q := by
  have hl : HasDerivWithinAt (fun t => if t ≤ q then f t else g t) v (Iic q) q :=
    hf.hasDerivWithinAt.congr (fun t ht => ite_eq_left ht) (ite_eq_left le_rfl)
  have hr : HasDerivWithinAt (fun t => if t ≤ q then f t else g t) v (Ici q) q := by
    apply hg.hasDerivWithinAt.congr
    · intro t ht
      by_cases h : t ≤ q
      · have : t = q := le_antisymm h ht
        subst t
        simpa only [ite_true, le_refl] using he
      · exact ite_eq_right h
    · simpa only [ite_true, le_refl] using he
  have hu := hl.union hr
  rw [Iic_union_Ici] at hu
  exact hu.hasDerivAt (by simp)

lemma criticalG_hasDerivAt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt criticalG (criticalVelocity * criticalReferenceRoot 0 t) t := by
  by_cases he : t = 1 / 4
  · subst t
    have h0 : criticalCoordinate (1 / 4) = 0 := by norm_num [criticalCoordinate, criticalA]
    have hd : HasDerivAt criticalH 0 (1 / 4) := by
      simpa only [h0, zero_mul, zero_div] using criticalH_hasDerivAt ht
    have hg : HasDerivAt (fun u => 2 * criticalPhi0 - criticalH u) 0 (1 / 4) := by
      simpa only [neg_zero] using hd.const_sub (2 * criticalPhi0)
    have hglue := hasDerivAt_glue_le hd hg (by rw [criticalH_quarter]; ring)
    have hz : criticalVelocity * criticalReferenceRoot 0 (1 / 4) = 0 := by
      norm_num [criticalReferenceRoot, criticalCoordinate, criticalA, nativeCubic]
    rw [hz]
    convert hglue using 1
    funext u
    norm_num [criticalG]
  · rcases lt_or_gt_of_ne he with hlt | hgt
    · have hv := critical_zero_root_before hlt.le
      have hne : criticalG =ᶠ[𝓝 t] criticalH :=
        ((eventually_lt_nhds hlt).mono fun u hu => ite_eq_left hu.le)
      have hd := (criticalH_hasDerivAt ht).congr_of_eventuallyEq hne
      simpa only [hv, mul_comm] using hd
    · have hv := critical_zero_root_after hgt ht.2
      have hne : criticalG =ᶠ[𝓝 t] fun u => 2 * criticalPhi0 - criticalH u :=
        ((eventually_gt_nhds hgt).mono fun u hu => ite_eq_right (not_le.mpr hu))
      have hd := ((criticalH_hasDerivAt ht).const_sub (2 * criticalPhi0)).congr_of_eventuallyEq hne
      simpa only [hv, mul_neg, neg_mul, mul_comm] using hd

lemma criticalG_quarter : criticalG (1 / 4) = criticalPhi0 := by
  simp only [criticalG, le_refl, ite_true, criticalH_quarter]

lemma criticalEnergyProfile_hasDerivAt (x : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (criticalEnergyProfile x)
      (-2 * criticalVelocity * criticalReferenceRoot 0 t / x) t := by
  convert (((criticalG_hasDerivAt ht).sub_const criticalPhi0).const_mul (-2)).div_const x using 1
  · funext u
    rfl
  · ring

lemma criticalCoordinate_from_quarter (t : ℝ) :
    criticalCoordinate t = criticalVelocity * ((t - 1 / 4 : ℝ) : ℂ) := by
  simp [criticalCoordinate, criticalA, criticalVelocity]
  ring

lemma criticalCoordinate_norm_from_quarter (t : ℝ) :
    ‖criticalCoordinate t‖ = criticalSpeed * |t - 1 / 4| := by
  rw [criticalCoordinate_from_quarter, norm_mul, criticalVelocity_norm,
    Complex.norm_real, Real.norm_eq_abs]

lemma criticalAux_norm_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖criticalAux t‖ ≤ 3 := by
  have hh := norm_add_le (criticalCoordinate t) (3 : ℂ)
  have hs : ‖criticalAux t‖ ^ 2 = ‖criticalCoordinate t + 3‖ := by
    rw [← criticalAux_square, norm_pow]
  norm_num only [Complex.norm_ofNat] at hh
  nlinarith [criticalCoordinate_norm_le ht, norm_nonneg (criticalAux t)]

lemma criticalH_quadratic_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖criticalH t - criticalPhi0‖ ≤ 3 * ‖criticalCoordinate t‖ ^ 2 := by
  have hs : uIcc (1 / 4 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
    uIcc_subset_Icc (by norm_num) ht
  have hgeom (u : ℝ) (hu : u ∈ uIcc (1 / 4 : ℝ) t) :
      ‖criticalCoordinate u‖ ≤ ‖criticalCoordinate t‖ := by
    rw [criticalCoordinate_norm_from_quarter, criticalCoordinate_norm_from_quarter]
    exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hu) criticalSpeed_pos.le
  have hbound (u : ℝ) (hu : u ∈ uIcc (1 / 4 : ℝ) t) :
      ‖deriv criticalH u‖ ≤ 3 * criticalSpeed * ‖criticalCoordinate t‖ := by
    rw [(criticalH_hasDerivAt (hs hu)).deriv, norm_mul, norm_div, norm_mul,
      criticalVelocity_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 3)]
    have hp : 1 ≤ Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    calc
      _ ≤ ‖criticalCoordinate u‖ * ‖criticalAux u‖ * criticalSpeed := by
        apply mul_le_mul_of_nonneg_right _ criticalSpeed_pos.le
        exact div_le_self (by positivity) hp
      _ ≤ ‖criticalCoordinate t‖ * 3 * criticalSpeed := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hgeom u hu) (criticalAux_norm_upper (hs hu))
            (norm_nonneg _) (norm_nonneg _)) criticalSpeed_pos.le
      _ = _ := by ring
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (criticalH_hasDerivAt (hs hu)).differentiableAt)
    hbound (convex_uIcc (1 / 4 : ℝ) t) left_mem_uIcc right_mem_uIcc
  rw [criticalH_quarter, Real.norm_eq_abs] at hb
  calc
    _ ≤ (3 * criticalSpeed * ‖criticalCoordinate t‖) * |t - 1 / 4| := hb
    _ = _ := by rw [criticalCoordinate_norm_from_quarter]; ring

lemma criticalG_quadratic_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖criticalG t - criticalPhi0‖ ≤ 3 * ‖criticalCoordinate t‖ ^ 2 := by
  unfold criticalG
  split_ifs
  · exact criticalH_quadratic_bound ht
  · have he : 2 * criticalPhi0 - criticalH t - criticalPhi0 =
        -(criticalH t - criticalPhi0) := by ring
    rw [he, norm_neg]
    exact criticalH_quadratic_bound ht

lemma criticalEnergyProfile_bound (x : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖criticalEnergyProfile x t‖ ≤ 6 * ‖criticalCoordinate t‖ ^ 2 / ‖x‖ := by
  rw [criticalEnergyProfile, norm_div, norm_mul]
  norm_num only [norm_neg, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right
    (by nlinarith [criticalG_quadratic_bound ht]) (norm_nonneg x)

lemma critical_initial_partial_identity :
    positiveLongPartial false 0 3 0 = criticalI0 + criticalG 0 - criticalPhi0 := by
  have hq := PainleveLongPartial.positiveLongPartial_critical_sum 0 (1 / 4)
  rw [PainleveLongPartial.zero_piece_integral 3
    (by norm_num [PainleveLongPartial.prefixEnd]),
    PainleveLongPartial.prefixPrimitive_critical] at hq
  have hb := PainleveLongPartial.positiveLongPartial_critical_sum 0 0
  rw [intervalIntegral.integral_same] at hb
  have hg0 : criticalG 0 = PainleveLongPartial.prefixPrimitive 3 0 := by
    norm_num [criticalG, criticalH_long]
  dsimp only [criticalI0]
  rw [hg0, hq, hb]
  unfold criticalPhi0
  ring

lemma critical_centering_at_initial (x s : ℂ) :
    criticalSigma x s + criticalEnergyProfile x 0 =
      s - 2 * positiveLongPartial false 0 3 0 / x := by
  rw [critical_initial_partial_identity]
  unfold criticalSigma criticalEnergyProfile
  ring

open PainleveEntranceEnergy PainleveLogEntrance PainleveActualEntry PainleveNativeEnergy

lemma critical_actual_scaled_sigma (w : ℕ → ℂ)
    (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => windowPoint n (w n) * criticalSigma (windowPoint n (w n))
      (actualNativeEnergy .upper (windowPoint n (w n)))) atTop (𝓝 (48 / 5)) := by
  have hh := (actual_window_scaled_energy w hw).sub_const (2 * criticalI0)
  rw [criticalI0_gap] at hh
  apply hh.congr'
  filter_upwards [moving_window_nonzero w hw] with n hn
  dsimp only [criticalSigma]
  field_simp [hn.1]

lemma critical_actual_norm_scale (w : ℕ → ℂ)
    (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => ‖windowPoint n (w n)‖ / windowScale n) atTop (𝓝 1) := by
  have hh := (moving_window_coordinate_scale w hw).norm
  norm_num only [norm_neg, norm_I] at hh
  apply hh.congr'
  filter_upwards [windowScale_tendsto.eventually_gt_atTop 0] with n hn
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]

lemma critical_actual_rho_sigma (w : ℕ → ℂ)
    (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => (‖windowPoint n (w n)‖ : ℂ) *
      criticalSigma (windowPoint n (w n))
        (actualNativeEnergy .upper (windowPoint n (w n))))
      atTop (𝓝 ((48 / 5 : ℂ) * I)) := by
  have hh := (critical_actual_scaled_sigma w hw).div
    (moving_window_coordinate_scale w hw) (by simp : (-I : ℂ) ≠ 0)
  have hn := Complex.continuous_ofReal.continuousAt.tendsto.comp (critical_actual_norm_scale w hw)
  have hl := hn.mul hh
  have hv : ((1 : ℝ) : ℂ) * ((48 / 5 : ℂ) / (-I)) = (48 / 5 : ℂ) * I := by
    simp [div_eq_mul_inv]
  rw [hv] at hl
  apply hl.congr'
  filter_upwards [moving_window_nonzero w hw,
    windowScale_tendsto.eventually_gt_atTop 0] with n hxn hρ
  simp only [Function.comp_apply, Complex.ofReal_div, Pi.div_apply]
  field_simp [hxn.1, Complex.ofReal_ne_zero.mpr hρ.ne']

lemma critical_actual_sigma_sector (w : ℕ → ℂ)
    (hw : Tendsto w atTop (𝓝 entryCenter)) :
    ∀ᶠ n : ℕ in atTop,
      let x := windowPoint n (w n)
      let σ := criticalSigma x (actualNativeEnergy .upper x)
      4 / ‖x‖ ≤ ‖σ‖ ∧ ‖σ‖ ≤ 32 / ‖x‖ ∧ ‖σ‖ ≤ 2 * σ.im := by
  have hh := critical_actual_rho_sigma w hw
  have hn := hh.norm
  have hi := Complex.continuous_im.continuousAt.tendsto.comp hh
  have hvaln : ‖(48 / 5 : ℂ) * I‖ = (48 / 5 : ℝ) := by norm_num
  have hvali : ((48 / 5 : ℂ) * I).im = (48 / 5 : ℝ) := by norm_num
  rw [hvaln] at hn
  rw [hvali] at hi
  have hd := (hi.const_mul 2).sub hn
  norm_num only [show (2 : ℝ) * (48 / 5) - 48 / 5 = 48 / 5 by norm_num] at hd
  filter_upwards [hn.eventually_const_lt (by norm_num : (4 : ℝ) < 48 / 5),
    hn.eventually_lt_const (by norm_num : (48 / 5 : ℝ) < 32),
    hd.eventually_const_lt (by norm_num : (0 : ℝ) < 48 / 5),
    moving_window_nonzero w hw] with n hlo hhi hsector hxn
  dsimp only
  have hx : 0 < ‖windowPoint n (w n)‖ := norm_pos_iff.mpr hxn.1
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    at hlo hhi hsector
  simp only [Function.comp_apply, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, add_zero] at hsector
  refine ⟨(div_le_iff₀ hx).mpr (by linarith),
    (le_div_iff₀ hx).mpr (by linarith), ?_⟩
  nlinarith

open PainleveNativeExpandedLower PainleveNote9FullDomain

lemma prefix_reference_arc_factor (s : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    prefixReferenceRoot 1 s t = prefixAnchoredRoot (prefixReferenceRoot 1 0 t) 1 s := by
  have hp : nativeCubic (expandedArc 1 (1 - t)) 0 ≠ 0 := by
    have hh := prefix_cubic_norm_lower 1 ht
    rw [prefixCoordinate_one] at hh
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hh)
  have he0 : expandedRatio 0 1 (1 - t) = 1 := by unfold expandedRatio; exact div_self hp
  have he : expandedRatio s 1 (1 - t) =
      1 + s / nativeCubic (expandedArc 1 (1 - t)) 0 := by
    unfold expandedRatio
    rw [show nativeCubic (expandedArc 1 (1 - t)) s =
      nativeCubic (expandedArc 1 (1 - t)) 0 + s by unfold nativeCubic; ring]
    rw [add_div, div_self hp]
  have h0 : prefixReferenceRoot 1 0 t = -expandedReferenceRoot 1 (1 - t) := by
    change -(expandedReferenceRoot 1 (1 - t) * sqrt (expandedRatio 0 1 (1 - t))) = _
    rw [he0, Complex.sqrt_one, mul_one]
  have hr := prefix_reference_square 1 0 t
  rw [prefixCoordinate_one] at hr
  rw [prefixAnchoredRoot, h0]
  change -(expandedReferenceRoot 1 (1 - t) * sqrt (expandedRatio s 1 (1 - t))) = _
  have hsquare : (-expandedReferenceRoot 1 (1 - t)) ^ 2 =
      nativeCubic (expandedArc 1 (1 - t)) 0 := by rwa [h0] at hr
  rw [one_mul, hsquare, prefixRootFactor, he]
  ring

/-- Static roots on the true three noncritical pieces differ by O(|s|)
uniformly down to s=0, with the actual sheet on the expanded arc. -/
theorem exists_prefix_static_root_lip : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 200 ∧
    ∀ s : ℂ, 0 ≤ s.im → ‖s‖ ≤ δ → ∀ (i : Fin 3) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ‖prefixReferenceRoot i s t - prefixReferenceRoot i 0 t‖ ≤ 20 * ‖s‖ := by
  obtain ⟨η, hη, _, hfac⟩ := exists_critical_factor_disk
  refine ⟨min (1 / 200) (η / 100), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro s hsIm hs i t ht
  have h0 : (1 / 20 : ℝ) ≤ ‖prefixReferenceRoot i 0 t‖ :=
    prefix_reference_norm_lower i (by norm_num) ht
  have h0n : prefixReferenceRoot i 0 t ≠ 0 := norm_pos_iff.mp (by linarith)
  by_cases hi : i = 1
  · subst i
    have hq : ‖s / (prefixReferenceRoot 1 0 t) ^ 2‖ ≤ η := by
      rw [prefix_reference_square, norm_div]
      have hp := prefix_cubic_norm_lower 1 ht
      apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hp)).mpr
      have hsη := hs.trans (min_le_right (1 / 200) (η / 100))
      nlinarith [mul_le_mul_of_nonneg_left hp hη.le]
    have hf := (critical_factor_bounds (hfac _ hq)).1
    have hh := prefixAnchoredRoot_lipschitz h0n (x := (1 : ℂ)) (by norm_num)
      (B := s) (C := 0) (by simpa using hf) (by norm_num [prefixRootFactor_zero])
    rw [prefix_reference_arc_factor s ht]
    simp only [prefixAnchoredRoot_zero, norm_one, one_mul, sub_zero] at hh
    calc
      _ ≤ ‖s‖ / ‖prefixReferenceRoot 1 0 t‖ := hh
      _ ≤ ‖s‖ / (1 / 20) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) h0
      _ = _ := by ring
  · have hir : (i.castSucc : Fin 4) ≠ 1 := by
      intro he
      apply hi
      apply Fin.ext
      have hv := congrArg (fun j : Fin 4 => j.val) he
      exact hv
    have hP := PainleveLongPartial.prefix_graph_cubic_im_nonneg i.castSucc hir ht
    change 0 ≤ (nativeCubic (prefixCoordinate i t) 0).im at hP
    have hPs : 0 ≤ (nativeCubic (prefixCoordinate i t) s).im := by
      have he : nativeCubic (prefixCoordinate i t) s =
          nativeCubic (prefixCoordinate i t) 0 + s := by
        unfold nativeCubic; ring
      rw [he, Complex.add_im]
      exact add_nonneg hP hsIm
    have heq (s : ℂ) : prefixReferenceRoot i s t = sqrt (nativeCubic (prefixCoordinate i t) s) := by
      fin_cases i
      · exact PainleveLongPartial.prefixR_zero s t
      · exact False.elim (hi rfl)
      · exact PainleveLongPartial.prefixR_two s t
    have hq0 := complex_sqrt_first_quadrant hP
    have hqs := complex_sqrt_first_quadrant hPs
    rw [← heq 0] at hq0
    rw [← heq s] at hqs
    have hsum := first_quadrant_sum_norm_lower hq0.1 hq0.2 hqs.1 hqs.2
    rw [add_comm] at hsum
    have he : (prefixReferenceRoot i s t - prefixReferenceRoot i 0 t) *
        (prefixReferenceRoot i s t + prefixReferenceRoot i 0 t) = s := by
      calc
        _ = prefixReferenceRoot i s t ^ 2 - prefixReferenceRoot i 0 t ^ 2 := by ring
        _ = _ := by rw [prefix_reference_square, prefix_reference_square]; unfold nativeCubic; ring
    have hn := congrArg norm he
    rw [norm_mul] at hn
    nlinarith [mul_le_mul_of_nonneg_left (h0.trans hsum)
      (norm_nonneg (prefixReferenceRoot i s t - prefixReferenceRoot i 0 t))]

theorem exists_prefix_velocity_zero_bound : ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧
    ∀ s x : ℂ, 0 ≤ s.im → ‖s‖ ≤ δ → T ≤ ‖x‖ → ‖x * s‖ ≤ 10 →
      ∀ (i : Fin 3) (f : PrefixSpace), ‖f‖ ≤ 30000 → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖prefixCurveV i s x f t - prefixReferenceRoot i 0 t‖ ≤ 601000 / ‖x‖ := by
  obtain ⟨δ, hδ, hδsmall, hlip⟩ := exists_prefix_static_root_lip
  obtain ⟨η, hη, _, hfac⟩ := exists_critical_factor_disk
  let T := 400 * 30000 / η + 1
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨δ, T, hδ, hT, ?_⟩
  intro s x hsIm hs hx hxs i f hf t ht
  have hxp : 0 < ‖x‖ := lt_of_lt_of_le hT hx
  have hss : ‖s‖ ≤ 1 / 200 := hs.trans hδsmall
  have hB : ‖prefixCurveState f t 1‖ ≤ 30000 :=
    (norm_le_pi_norm _ 1).trans ((prefixCurveState_norm f t).trans hf)
  have hr := prefix_reference_norm_lower i hss ht
  have hq := prefix_ratio_bound hη (by norm_num : (0 : ℝ) ≤ 30000) i hss hx ht hB
  have hfc := (critical_factor_bounds (hfac _ hq)).1
  have hdiff := prefixAnchoredRoot_lipschitz
    (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hr)) (norm_pos_iff.mp hxp)
    (B := prefixCurveState f t 1) (C := 0) hfc (by norm_num [prefixRootFactor_zero])
  rw [prefixAnchoredRoot_zero] at hdiff
  have hrough : ‖prefixCurveV i s x f t - prefixReferenceRoot i s t‖ ≤ 600000 / ‖x‖ := by
    apply hdiff.trans
    simp only [sub_zero]
    have hden : ‖x‖ / 20 ≤ ‖x‖ * ‖prefixReferenceRoot i s t‖ := by nlinarith
    calc
      _ ≤ 30000 / (‖x‖ / 20) :=
        div_le_div₀ (by norm_num) hB (by positivity) hden
      _ = _ := by field_simp; norm_num
  have hsn : ‖s‖ ≤ 10 / ‖x‖ := by
    rw [norm_mul] at hxs
    exact (le_div_iff₀ hxp).mpr (by nlinarith)
  calc
    _ ≤ ‖prefixCurveV i s x f t - prefixReferenceRoot i s t‖ +
        ‖prefixReferenceRoot i s t - prefixReferenceRoot i 0 t‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 600000 / ‖x‖ + 20 * (10 / ‖x‖) := by
      gcongr
      exact (hlip s hsIm hs i t ht).trans (by gcongr)
    _ ≤ _ := by field_simp; norm_num

lemma critical_prefix_integrand_bound {x A V r v : ℂ}
    (hx : 1 ≤ ‖x‖) (hA : ‖A‖ ≤ 30000) (hAl : ‖A‖ ≤ ‖x‖ / 2)
    (hV : ‖V - r‖ ≤ 601000 / ‖x‖) (hr : ‖r‖ ≤ 20) (hv : ‖v‖ ≤ 30) :
    ‖v * (-2 * V / (x + A) + (784 / 625 : ℂ) / (x + A) ^ 4) + 2 * (r * v) / x‖ ≤
      1000000000 / ‖x‖ ^ 2 := by
  have hxp : 0 < ‖x‖ := by linarith
  have hInv := critical_shift_inverse_bound hxp hAl
  have hDif := critical_shift_inverse_difference hxp hAl
    (show ‖(0 : ℂ)‖ ≤ ‖x‖ / 2 by simp only [norm_zero]; positivity)
  simp only [add_zero, sub_zero] at hDif
  have he : v * (-2 * V / (x + A) + (784 / 625 : ℂ) / (x + A) ^ 4) +
      2 * (r * v) / x = v * (-2 * ((V - r) * (x + A)⁻¹ +
        r * ((x + A)⁻¹ - x⁻¹)) + (784 / 625 : ℂ) * ((x + A)⁻¹) ^ 4) := by
    simp only [div_eq_mul_inv, inv_pow]
    ring
  rw [he, norm_mul]
  have hres : ‖-2 * ((V - r) * (x + A)⁻¹ + r * ((x + A)⁻¹ - x⁻¹)) +
      (784 / 625 : ℂ) * ((x + A)⁻¹) ^ 4‖ ≤ 7204032 / ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖-2 * ((V - r) * (x + A)⁻¹ + r * ((x + A)⁻¹ - x⁻¹))‖ +
          ‖(784 / 625 : ℂ) * ((x + A)⁻¹) ^ 4‖ := norm_add_le _ _
      _ = 2 * ‖(V - r) * (x + A)⁻¹ + r * ((x + A)⁻¹ - x⁻¹)‖ +
          (784 / 625 : ℝ) * ‖(x + A)⁻¹‖ ^ 4 := by
        simp only [norm_mul, norm_pow]
        norm_num
      _ ≤ 2 * (‖V - r‖ * ‖(x + A)⁻¹‖ + ‖r‖ * ‖(x + A)⁻¹ - x⁻¹‖) +
          (784 / 625 : ℝ) * ‖(x + A)⁻¹‖ ^ 4 := by
        gcongr
        simpa only [norm_mul] using norm_add_le ((V - r) * (x + A)⁻¹)
          (r * ((x + A)⁻¹ - x⁻¹))
      _ ≤ 2 * ((601000 / ‖x‖) * (2 / ‖x‖) + 20 * (4 * 30000 / ‖x‖ ^ 2)) +
          2 * (2 / ‖x‖) ^ 4 := by
        have hfour : (784 / 625 : ℝ) ≤ 2 := by norm_num
        gcongr
        exact hDif.trans (by gcongr)
      _ ≤ 7204032 / ‖x‖ ^ 2 := by
        have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
        field_simp
        nlinarith
  calc
    _ ≤ 30 * (7204032 / ‖x‖ ^ 2) := mul_le_mul hv hres (norm_nonneg _) (by norm_num)
    _ ≤ _ := by apply (le_div_iff₀ (by positivity : 0 < ‖x‖ ^ 2)).mpr; field_simp; norm_num

lemma prefix_zero_form_continuousOn (i : Fin 3) :
    ContinuousOn (fun t => prefixReferenceRoot i 0 t * prefixVelocity i t) (Icc (0 : ℝ) 1) := by
  have he : PainleveLongPartial.prefixEnd i.castSucc = 1 := by fin_cases i <;> rfl
  have hh := PainleveLongPartial.zero_form_continuousOn i.castSucc
  rw [he] at hh
  exact hh

lemma actual_prefix_velocity_continuousOn {i : Fin 3} {s x : ℂ}
    {b : PrefixState} {f : PrefixSpace} (hq : IsActualPrefixPiece i s x b f) :
    ContinuousOn (prefixCurveV i s x f) (Icc (0 : ℝ) 1) := by
  have hc : ContinuousOn (fun t => deriv (PainleveBorel.actualNativeSolution .upper)
      (prefixCurveX x f t)) (Icc (0 : ℝ) 1) := by
    intro t ht
    have ha := (hq.2.2 t ht).1
    exact (ha.deriv.continuousAt.comp
      (f := prefixCurveX x f) (prefixCurveX_continuous x f).continuousAt).continuousWithinAt
  apply hc.congr
  intro t ht
  exact (hq.2.2 t ht).2.2.1.symm

lemma actual_prefix_energy_integrable {i : Fin 3} {s x : ℂ}
    {b : PrefixState} {f : PrefixSpace} (hq : IsActualPrefixPiece i s x b f)
    (hf : ‖f‖ ≤ 30000) (hx : 60001 ≤ ‖x‖) :
    IntervalIntegrable (fun t => prefixVelocity i t *
      (-2 * prefixCurveV i s x f t / prefixCurveX x f t +
        (784 / 625 : ℂ) / prefixCurveX x f t ^ 4)) volume 0 1 := by
  have hc := actual_prefix_velocity_continuousOn hq
  have hXc := (prefixCurveX_continuous x f).continuousOn (s := Icc (0 : ℝ) 1)
  have hXn (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : prefixCurveX x f t ≠ 0 := by
    have hA : ‖prefixCurveState f t 0‖ ≤ 30000 :=
      (norm_le_pi_norm _ 0).trans ((prefixCurveState_norm f t).trans hf)
    have hh := critical_shift_lower (x := x) (A := prefixCurveState f t 0)
      (show ‖prefixCurveState f t 0‖ ≤ ‖x‖ / 2 by linarith)
    exact norm_pos_iff.mp (by change 0 < ‖x + prefixCurveState f t 0‖; linarith)
  have hcont : ContinuousOn (fun t => prefixVelocity i t *
      (-2 * prefixCurveV i s x f t / prefixCurveX x f t +
        (784 / 625 : ℂ) / prefixCurveX x f t ^ 4)) (Icc (0 : ℝ) 1) :=
    (prefixVelocity_continuous i).continuousOn.mul
      (((continuousOn_const.mul hc).div hXc hXn).add
        (continuousOn_const.div (hXc.pow 4) (fun t ht => pow_ne_zero 4 (hXn t ht))))
  exact hcont.intervalIntegrable_of_Icc (by norm_num)

lemma actual_prefix_centered_increment_bound {i : Fin 3} {s x : ℂ}
    {b : PrefixState} {f : PrefixSpace} (hq : IsActualPrefixPiece i s x b f)
    (hf : ‖f‖ ≤ 30000) (hx : 60001 ≤ ‖x‖)
    (hvel : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖prefixCurveV i s x f t - prefixReferenceRoot i 0 t‖ ≤ 601000 / ‖x‖) :
    ‖prefixCurveS s x f 1 - prefixCurveS s x f 0 +
      2 * (∫ t in (0 : ℝ)..1, prefixReferenceRoot i 0 t * prefixVelocity i t) / x‖ ≤
        1000000000 / ‖x‖ ^ 2 := by
  let F := fun t => prefixVelocity i t *
    (-2 * prefixCurveV i s x f t / prefixCurveX x f t +
      (784 / 625 : ℂ) / prefixCurveX x f t ^ 4)
  let Z := fun t => prefixReferenceRoot i 0 t * prefixVelocity i t
  have hFi : IntervalIntegrable F volume 0 1 := actual_prefix_energy_integrable hq hf hx
  have hZi : IntervalIntegrable Z volume 0 1 :=
    (prefix_zero_form_continuousOn i).intervalIntegrable_of_Icc (by norm_num)
  have hEq : prefixCurveS s x f 1 - prefixCurveS s x f 0 = ∫ t in (0 : ℝ)..1, F t := by
    obtain ⟨_, _, _, _, _, _, _, _, he⟩ := hq.2.2 1 (by norm_num)
    change prefixCurveS s x f 1 = prefixCurveS s x f 0 + ∫ t in (0 : ℝ)..1, F t at he
    rw [he]
    ring
  rw [hEq]
  have he : (∫ t in (0 : ℝ)..1, F t) + 2 * (∫ t in (0 : ℝ)..1, Z t) / x =
      ∫ t in (0 : ℝ)..1, (F t + 2 * Z t / x) := by
    rw [intervalIntegral.integral_add hFi ((hZi.const_mul 2).div_const x),
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
  rw [he]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (fun t ht => by
      have htm : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact ⟨ht.1.le, ht.2⟩
      have hA : ‖prefixCurveState f t 0‖ ≤ 30000 :=
        (norm_le_pi_norm _ 0).trans ((prefixCurveState_norm f t).trans hf)
      exact critical_prefix_integrand_bound (by linarith : 1 ≤ ‖x‖) hA
        (by linarith : ‖prefixCurveState f t 0‖ ≤ ‖x‖ / 2)
        (hvel t htm) (prefixReferenceRoot_norm_upper i (by norm_num) htm)
        (prefixVelocity_norm_upper i t))
  simpa only [F, Z, prefixCurveX, sub_zero, abs_one, mul_one] using hi

/-- The true joined three-piece producer supplies the centered O(rho^-2)
initial energy error for the critical Volterra problem. -/
theorem exists_actual_centered_prefix_seed_bounds : ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧
    ∀ s x : ℂ, 0 ≤ s.im → ‖s‖ ≤ δ → T ≤ ‖x‖ → ‖x * s‖ ≤ 10 →
      ∀ f : Fin 3 → PrefixSpace,
        f 0 ⟨0, by norm_num⟩ = 0 →
        f 1 ⟨0, by norm_num⟩ = f 0 ⟨1, by norm_num⟩ →
        f 2 ⟨0, by norm_num⟩ = f 1 ⟨1, by norm_num⟩ →
        (∀ i, ‖f i‖ ≤ 30000 ∧ IsActualPrefixPiece i s x (f i ⟨0, by norm_num⟩) (f i)) →
        ‖prefixCurveS s x (f 2) 1 - (criticalSigma x s + criticalEnergyProfile x 0)‖ ≤
          3000000000 / ‖x‖ ^ 2 := by
  obtain ⟨δ, T, hδ, hT, hvel⟩ := exists_prefix_velocity_zero_bound
  refine ⟨δ, max T 60001, hδ, lt_of_lt_of_le hT (le_max_left _ _), ?_⟩
  intro s x hsIm hs hx hxs f hf0 hj0 hj1 hq
  have hxT : T ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hxB : 60001 ≤ ‖x‖ := (le_max_right _ _).trans hx
  let Z := fun i : Fin 3 => ∫ t in (0 : ℝ)..1,
    prefixReferenceRoot i 0 t * prefixVelocity i t
  have hb (i : Fin 3) :
      ‖prefixCurveS s x (f i) 1 - prefixCurveS s x (f i) 0 + 2 * Z i / x‖ ≤
        1000000000 / ‖x‖ ^ 2 :=
    actual_prefix_centered_increment_bound (hq i).2 (hq i).1 hxB
      (hvel s x hsIm hs hxT hxs i (f i) (hq i).1)
  have hStart : prefixCurveS s x (f 0) 0 = s := by
    simp only [prefixCurveS, prefixCurveState_at _ (by norm_num : (0 : ℝ) ∈ Icc 0 1),
      hf0, Pi.zero_apply, zero_div, add_zero]
  have hJoin0 : prefixCurveS s x (f 1) 0 = prefixCurveS s x (f 0) 1 := by
    simp only [prefixCurveS, prefixCurveState_at _ (by norm_num : (0 : ℝ) ∈ Icc 0 1),
      prefixCurveState_at _ (by norm_num : (1 : ℝ) ∈ Icc 0 1), hj0]
  have hJoin1 : prefixCurveS s x (f 2) 0 = prefixCurveS s x (f 1) 1 := by
    simp only [prefixCurveS, prefixCurveState_at _ (by norm_num : (0 : ℝ) ∈ Icc 0 1),
      prefixCurveState_at _ (by norm_num : (1 : ℝ) ∈ Icc 0 1), hj1]
  have hZ : positiveLongPartial false 0 3 0 = Z 0 + Z 1 + Z 2 := by
    rw [PainleveLongPartial.positiveLongPartial_critical_sum,
      intervalIntegral.integral_same, add_zero]
    rfl
  have hsum : prefixCurveS s x (f 2) 1 - (criticalSigma x s + criticalEnergyProfile x 0) =
      (prefixCurveS s x (f 0) 1 - prefixCurveS s x (f 0) 0 + 2 * Z 0 / x) +
      (prefixCurveS s x (f 1) 1 - prefixCurveS s x (f 1) 0 + 2 * Z 1 / x) +
      (prefixCurveS s x (f 2) 1 - prefixCurveS s x (f 2) 0 + 2 * Z 2 / x) := by
    rw [critical_centering_at_initial, hZ, hStart, hJoin0, hJoin1]
    ring
  rw [hsum]
  calc
    _ ≤ (‖prefixCurveS s x (f 0) 1 - prefixCurveS s x (f 0) 0 + 2 * Z 0 / x‖ +
      ‖prefixCurveS s x (f 1) 1 - prefixCurveS s x (f 1) 0 + 2 * Z 1 / x‖) +
      ‖prefixCurveS s x (f 2) 1 - prefixCurveS s x (f 2) 0 + 2 * Z 2 / x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 1000000000 / ‖x‖ ^ 2 + 1000000000 / ‖x‖ ^ 2 + 1000000000 / ‖x‖ ^ 2 :=
      add_le_add (add_le_add (hb 0) (hb 1)) (hb 2)
    _ = _ := by ring

lemma critical_actual_native_direction (w : ℕ → ℂ)
    (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => windowPoint n (w n) / (‖windowPoint n (w n)‖ : ℂ))
      atTop (𝓝 (-I)) := by
  have hn := Complex.continuous_ofReal.continuousAt.tendsto.comp (critical_actual_norm_scale w hw)
  have hh := (moving_window_coordinate_scale w hw).div hn (by norm_num)
  norm_num only [Complex.ofReal_one, div_one] at hh
  apply hh.congr'
  filter_upwards [moving_window_nonzero w hw, windowScale_tendsto.eventually_gt_atTop 0]
    with n hx hρ
  simp only [Pi.div_apply, Function.comp_apply, Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hρ.ne',
    Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hx.1).ne']

lemma critical_actual_lower_half (w : ℕ → ℂ)
    (hw : Tendsto w atTop (𝓝 entryCenter)) :
    ∀ᶠ n : ℕ in atTop, (windowPoint n (w n)).im ≤ -‖windowPoint n (w n)‖ / 2 := by
  have hi := Complex.continuous_im.continuousAt.tendsto.comp (critical_actual_native_direction w hw)
  have hi' : Tendsto (fun n => (windowPoint n (w n)).im / ‖windowPoint n (w n)‖)
      atTop (𝓝 (-1 : ℝ)) := by
    simpa only [Function.comp_def, Complex.div_ofReal_im, Complex.neg_im, Complex.I_im] using hi
  filter_upwards [hi'.eventually_lt_const (by norm_num : (-1 : ℝ) < -1 / 2),
    moving_window_nonzero w hw] with n hn hx
  have he := (div_lt_iff₀ (norm_pos_iff.mpr hx.1)).mp hn
  linarith

end WP.Analysis.PainleveCriticalSegment
