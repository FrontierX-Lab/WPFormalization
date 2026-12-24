import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourZeroLine

/-! The original actual arc reference lift has its own true primitive.
Its endpoint signs are calculated from the frozen auxiliary root, not chosen. -/
noncomputable section
namespace WP.Analysis.PainleveNativeLowerContour
open Complex Set Filter MeasureTheory PainleveNativeElliptic
open scoped Topology

def lowerArcZeroPrimitive (t : ℝ) : ℂ :=
  lowerDegeneratePrimitive (lowerArcCoordinate (t : ℂ)) (lowerArcAuxRoot (t : ℂ))

lemma lowerArcAuxRoot_real_analytic (t : ℝ) :
    AnalyticAt ℂ lowerArcAuxRoot (t : ℂ) := by
  have hw : AnalyticAt ℂ lowerArcAuxRadicand (t : ℂ) := by
    unfold lowerArcAuxRadicand
    fun_prop
  unfold lowerArcAuxRoot
  have he : AnalyticAt ℂ (fun z => exp (-((Real.pi : ℂ) * I) * z / 2)) (t : ℂ) := by
    fun_prop
  exact he.mul ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _
    (Or.inl (lowerArcAuxRadicand_real_pos t))).comp hw)

lemma lowerArcAuxRoot_real_continuous : Continuous (fun t : ℝ => lowerArcAuxRoot (t : ℂ)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (lowerArcAuxRoot_real_analytic t).continuousAt.comp Complex.continuous_ofReal.continuousAt

lemma lowerArcAuxRoot_real_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x : ℝ => lowerArcAuxRoot (x : ℂ))
      (lowerArcVelocity (t : ℂ) / (2 * lowerArcAuxRoot (t : ℂ))) t := by
  have hv := (lowerArcAuxRoot_real_analytic t).differentiableAt.hasDerivAt.comp_ofReal
  have hu := ((lowerArc_hasDerivAt (t : ℂ)).comp_ofReal).add_const 3
  have he : HasDerivAt (fun x : ℝ => lowerArcAuxRoot (x : ℂ) ^ 2)
      (lowerArcVelocity (t : ℂ)) t := by
    simpa only [lowerArcAuxRoot_square] using hu
  have hd := (hv.pow 2).unique he
  apply hv.congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) (lowerArcAuxRoot_ne_zero t))).mpr
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc, mul_comm, mul_left_comm] using hd

lemma lowerArcZeroPrimitive_continuous : Continuous lowerArcZeroPrimitive := by
  unfold lowerArcZeroPrimitive lowerDegeneratePrimitive
  exact (continuous_const.mul (lowerArcCoordinate_real_continuous.sub continuous_const)).mul
    (lowerArcAuxRoot_real_continuous.pow 3)

lemma lowerArcZeroPrimitive_hasDerivAt (t : ℝ) :
    HasDerivAt lowerArcZeroPrimitive
      (-(lowerArcRoot 0 (t : ℂ) * lowerArcVelocity (t : ℂ))) t := by
  have hh := lowerDegeneratePrimitive_hasDerivAt ((lowerArc_hasDerivAt (t : ℂ)).comp_ofReal)
    (lowerArcAuxRoot_real_hasDerivAt t) (lowerArcAuxRoot_square t) (lowerArcAuxRoot_ne_zero t)
  convert hh using 1
  · rfl
  · rw [lowerArcRoot_zero_eq_reference]
    unfold lowerArcReferenceRoot
    ring

lemma lowerArc_zero_integral_endpoints :
    (∫ t : ℝ in (0 : ℝ)..1, lowerArcRoot 0 (t : ℂ) * lowerArcVelocity (t : ℂ)) =
      lowerArcZeroPrimitive 0 - lowerArcZeroPrimitive 1 := by
  have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ht : t ∈ uIcc (0 : ℝ) 1) => lowerArcZeroPrimitive_hasDerivAt t)
    ((nativeLowerContourPeriod_zero_integrable.2).neg)
  rw [intervalIntegral.integral_neg] at hp
  linear_combination -hp

lemma lowerArcZeroPrimitive_join : lowerArcZeroPrimitive 0 = lowerRealPrimitive 1 := by
  have hv : lowerRealAuxRoot 1 = 2 := by
    have hh := Complex.sqrt_of_nonneg (a := ((4 : ℝ) : ℂ)) (by
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 4))
    norm_num at hh
    calc
      lowerRealAuxRoot 1 = sqrt (4 : ℂ) := by unfold lowerRealAuxRoot; congr 1; norm_num
      _ = 2 := hh
  simp only [lowerArcZeroPrimitive, lowerRealPrimitive, Complex.ofReal_zero,
    Complex.ofReal_one, lowerArc_endpoints.1, lowerArcAuxRoot_zero, hv]

lemma lowerArcZeroPrimitive_base : lowerArcZeroPrimitive 1 = -lowerRealPrimitive (-4) := by
  have hv : lowerRealAuxRoot (-4) = I := by norm_num [lowerRealAuxRoot, Complex.sqrt_neg_one]
  simp only [lowerArcZeroPrimitive, lowerRealPrimitive, Complex.ofReal_one,
    lowerArc_endpoints.2, lowerArcAuxRoot_one, hv, lowerDegeneratePrimitive]
  norm_num [pow_succ]

end WP.Analysis.PainleveNativeLowerContour
