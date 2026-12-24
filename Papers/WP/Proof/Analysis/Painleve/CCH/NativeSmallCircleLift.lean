import Papers.WP.Proof.Analysis.Painleve.CCH.NativeCircleGeometry

/-! A second actual circle, with a branch defined on an energy disk including
zero. At zero the fiber is singular, but this entire lifted path is regular. -/
noncomputable section
namespace WP.Analysis.PainleveNativeSmallCircle
open Complex Set Filter PainleveNativeElliptic PainleveNativeCircle
open scoped Topology

def smallCircleDomain : Set ℂ := {s | ‖s‖ < 1 / 6}

def smallCircleRadicand (s z : ℂ) : ℂ :=
  1 + circlePhase z / 3 + s / circlePhase z ^ 2

def smallCircleRoot (s z : ℂ) : ℂ := circlePhase z * sqrt (smallCircleRadicand s z)

def smallCircleVelocity (z : ℂ) : ℂ := (2 * (Real.pi : ℂ) * I) * circlePhase z

lemma smallCircleDomain_open : IsOpen smallCircleDomain :=
  isOpen_lt continuous_norm continuous_const

lemma smallCircleDomain_zero : 0 ∈ smallCircleDomain := by norm_num [smallCircleDomain]

lemma smallCircleRadicand_real_lower {s : ℂ} (hs : s ∈ smallCircleDomain) (t : ℝ) :
    (1 / 2 : ℝ) < (smallCircleRadicand s (t : ℂ)).re := by
  have h1 := (abs_le.mp (abs_re_le_norm (circlePhase (t : ℂ) / 3))).1
  have h2 := (abs_le.mp (abs_re_le_norm (s / circlePhase (t : ℂ) ^ 2))).1
  rw [norm_div, circlePhase_real_norm] at h1
  rw [norm_div, norm_pow, circlePhase_real_norm] at h2
  norm_num at h1 h2
  change ‖s‖ < 1 / 6 at hs
  simp only [smallCircleRadicand, Complex.add_re, Complex.one_re]
  have hd : (circlePhase (t : ℂ) / 3).re = (circlePhase (t : ℂ)).re / 3 := by
    norm_num [Complex.div_re]
  rw [hd]
  linarith

lemma smallCircleRoot_square (s : ℂ) (t : ℝ) :
    smallCircleRoot s (t : ℂ) ^ 2 = nativeCubic (circlePhase (t : ℂ)) s := by
  have hh : sqrt (smallCircleRadicand s (t : ℂ)) ^ 2 =
      smallCircleRadicand s (t : ℂ) :=
    Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
  unfold smallCircleRoot
  rw [mul_pow, hh]
  unfold smallCircleRadicand nativeCubic
  field_simp [circlePhase_ne_zero (t : ℂ)]
  ring

lemma smallCircleRoot_real_ne_zero {s : ℂ} (hs : s ∈ smallCircleDomain) (t : ℝ) :
    smallCircleRoot s (t : ℂ) ≠ 0 := by
  have hz : smallCircleRadicand s (t : ℂ) ≠ 0 := by
    intro h
    have hh := smallCircleRadicand_real_lower hs t
    rw [h] at hh
    norm_num at hh
  apply mul_ne_zero (circlePhase_ne_zero _)
  intro h
  have hh := Complex.cpow_nat_inv_pow (smallCircleRadicand s (t : ℂ))
    (by norm_num : (2 : ℕ) ≠ 0)
  change sqrt (smallCircleRadicand s (t : ℂ)) ^ 2 = _ at hh
  rw [h, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
  exact hz hh.symm

lemma smallCircleRoot_periodic (s z : ℂ) :
    smallCircleRoot s (z + 1) = smallCircleRoot s z := by
  simp only [smallCircleRoot, smallCircleRadicand, circlePhase_periodic]

lemma smallCircleRoot_joint_continuous :
    ContinuousOn (fun p : ℂ × ℝ => smallCircleRoot p.1 (p.2 : ℂ))
      (smallCircleDomain ×ˢ Icc (0 : ℝ) 1) := by
  have hp : Continuous (fun p : ℂ × ℝ => circlePhase (p.2 : ℂ)) := by
    unfold circlePhase
    fun_prop
  have hr : Continuous (fun p : ℂ × ℝ => smallCircleRadicand p.1 (p.2 : ℂ)) :=
    (continuous_const.add (hp.div_const 3)).add
      (continuous_fst.div (hp.pow 2) (fun p => pow_ne_zero 2 (circlePhase_ne_zero _)))
  apply hp.continuousOn.mul
  intro p hp'
  exact ((Complex.continuousAt_sqrt (Or.inl (by
    linarith [smallCircleRadicand_real_lower hp'.1 p.2]))).comp
      (f := fun p : ℂ × ℝ => smallCircleRadicand p.1 (p.2 : ℂ))
      hr.continuousAt).continuousWithinAt

lemma smallCircleRoot_real_analytic {s : ℂ} (hs : s ∈ smallCircleDomain) (t : ℝ) :
    AnalyticAt ℂ (smallCircleRoot s) (t : ℂ) := by
  have hr : AnalyticAt ℂ (smallCircleRadicand s) (t : ℂ) :=
    (analyticAt_const.add ((circlePhase_analytic _).div_const (c := 3))).add
      (analyticAt_const.div ((circlePhase_analytic _).pow 2)
        (pow_ne_zero 2 (circlePhase_ne_zero _)))
  have hsl : smallCircleRadicand s (t : ℂ) ∈ slitPlane :=
    Or.inl (lt_trans (by norm_num) (smallCircleRadicand_real_lower hs t))
  exact (circlePhase_analytic _).mul
    ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hsl).comp hr)

lemma smallCircleRoot_real_continuous {s : ℂ} (hs : s ∈ smallCircleDomain) :
    Continuous (fun t : ℝ => smallCircleRoot s (t : ℂ)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (smallCircleRoot_real_analytic hs t).continuousAt.comp
      Complex.continuous_ofReal.continuousAt

lemma smallCircleRoot_parameter_analytic {s : ℂ} (hs : s ∈ smallCircleDomain) (t : ℝ) :
    AnalyticAt ℂ (fun q => smallCircleRoot q (t : ℂ)) s := by
  have hr : AnalyticAt ℂ (fun q => smallCircleRadicand q (t : ℂ)) s :=
    analyticAt_const.add (analyticAt_id.div_const) 
  have hsl : smallCircleRadicand s (t : ℂ) ∈ slitPlane :=
    Or.inl (lt_trans (by norm_num) (smallCircleRadicand_real_lower hs t))
  exact analyticAt_const.mul
    ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hsl).comp
      (f := fun q : ℂ => smallCircleRadicand q (t : ℂ)) hr)

lemma smallCircleRoot_parameter_hasDerivAt {s : ℂ} (hs : s ∈ smallCircleDomain) (t : ℝ) :
    HasDerivAt (fun q => smallCircleRoot q (t : ℂ))
      (1 / (2 * smallCircleRoot s (t : ℂ))) s := by
  have hr := (smallCircleRoot_parameter_analytic hs t).differentiableAt.hasDerivAt
  have hq := hr.pow 2
  have hq' : HasDerivAt (fun q => smallCircleRoot q (t : ℂ) ^ 2) 1 s := by
    have hid : HasDerivAt (fun q : ℂ => q) 1 s := hasDerivAt_id s
    simpa only [smallCircleRoot_square, nativeCubic] using
      hid.const_add (circlePhase (t : ℂ) ^ 3 / 3 + circlePhase (t : ℂ) ^ 2)
  have he := hq.unique hq'
  apply hr.congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) (smallCircleRoot_real_ne_zero hs t))).mpr
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc, mul_comm, mul_left_comm]
    using he

/-- Regularity of these actual points also holds at the singular fiber s=0. -/
theorem smallCircleRoot_nonsingular {s : ℂ} (hs : s ∈ smallCircleDomain) (t : ℝ) :
    (nativeWeierstrass s).toAffine.Nonsingular (circlePhase (t : ℂ))
      (((Real.sqrt 3 : ℝ) : ℂ) * smallCircleRoot s (t : ℂ)) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨(nativeWeierstrass_equation_iff _ _ _).mpr (smallCircleRoot_square s t), Or.inr ?_⟩
  simpa only [nativeWeierstrass, zero_mul, add_zero, mul_assoc] using
    mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
      (mul_ne_zero native_vertical_scale_ne_zero (smallCircleRoot_real_ne_zero hs t))

end WP.Analysis.PainleveNativeSmallCircle
