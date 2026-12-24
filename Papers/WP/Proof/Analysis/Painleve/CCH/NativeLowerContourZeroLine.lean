import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourZeroBoundary

/-! The true zero-energy line root and its primitive. The root is real-
parameter differentiable off -3, including the negative-real sqrt branch. -/
noncomputable section
namespace WP.Analysis.PainleveNativeLowerContour
open Complex Set Filter MeasureTheory PainleveNativeElliptic
open scoped Topology

def lowerRealAuxRoot (x : ℝ) : ℂ := sqrt ((x : ℂ) + 3)

def lowerZeroScalarRoot (x : ℝ) : ℂ := -sqrt (nativeCubic (x : ℂ) 0)

def lowerDegeneratePrimitive (u v : ℂ) : ℂ :=
  (2 / (5 * ((Real.sqrt 3 : ℝ) : ℂ))) * (u - 2) * v ^ 3

def lowerRealPrimitive (x : ℝ) : ℂ := lowerDegeneratePrimitive (x : ℂ) (lowerRealAuxRoot x)

def lowerRealRootCandidate (x : ℝ) : ℂ := (x : ℂ) * lowerRealAuxRoot x / (Real.sqrt 3 : ℝ)

lemma lowerRealAuxRoot_square (x : ℝ) : lowerRealAuxRoot x ^ 2 = (x : ℂ) + 3 :=
  lowerSqrt_square _

lemma lowerRealAuxRoot_continuous : Continuous lowerRealAuxRoot := by
  have he : lowerRealAuxRoot = fun x : ℝ => lowerUpperSqrtFormula ((x : ℂ) + 3) := by
    funext x
    exact lowerSqrt_eq_upperFormula (by simp)
  rw [he]
  exact lowerUpperSqrtFormula_continuous.comp (by fun_prop)

lemma lowerRealAuxRoot_nonneg (x : ℝ) :
    0 ≤ (lowerRealAuxRoot x).re ∧ 0 ≤ (lowerRealAuxRoot x).im := by
  refine ⟨lowerSqrt_re_nonneg _, ?_⟩
  change 0 ≤ (((x : ℂ) + 3) ^ (2⁻¹ : ℂ)).im
  rw [Complex.cpow_inv_two_im_eq_sqrt (by simp)]
  exact Real.sqrt_nonneg _

lemma lowerRealAuxRoot_ne_zero {x : ℝ} (hx : x ≠ -3) : lowerRealAuxRoot x ≠ 0 := by
  intro he
  have hh := congrArg Complex.re (lowerRealAuxRoot_square x)
  rw [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
  norm_num at hh
  apply hx
  linarith

lemma lowerRealAuxRoot_hasDerivAt {x : ℝ} (hx : x ≠ -3) :
    HasDerivAt lowerRealAuxRoot (1 / (2 * lowerRealAuxRoot x)) x := by
  have hn : x + 3 ≠ 0 := by intro h; apply hx; linarith
  have hd : DifferentiableAt ℝ (fun y : ℝ => ((y + 3 : ℝ) : ℂ) ^ (2⁻¹ : ℂ)) x :=
    ((hasDerivAt_id x).add_const 3).differentiableAt.ofReal_cpow_const hn (by norm_num)
  have hv : DifferentiableAt ℝ lowerRealAuxRoot x := by
    change DifferentiableAt ℝ (fun y : ℝ => ((y : ℂ) + 3) ^ (2⁻¹ : ℂ)) x
    simpa only [Complex.ofReal_add, Complex.ofReal_ofNat] using hd
  have hh := hv.hasDerivAt
  have hu : HasDerivAt (fun y : ℝ => (y : ℂ) + 3) 1 x :=
    ((hasDerivAt_id (x : ℂ)).add_const 3).comp_ofReal
  have he := (hh.pow 2).unique (hu.congr_of_eventuallyEq
    (Eventually.of_forall lowerRealAuxRoot_square))
  apply hh.congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) (lowerRealAuxRoot_ne_zero hx))).mpr
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc, mul_comm, mul_left_comm] using he

lemma lowerDegeneratePrimitive_hasDerivAt {u v : ℝ → ℂ} {t : ℝ} {g : ℂ}
    (hu : HasDerivAt u g t) (hv : HasDerivAt v (g / (2 * v t)) t)
    (hs : v t ^ 2 = u t + 3) (hn : v t ≠ 0) :
    HasDerivAt (fun x => lowerDegeneratePrimitive (u x) (v x))
      ((u t * v t / ((Real.sqrt 3 : ℝ) : ℂ)) * g) t := by
  have hc := native_vertical_scale_ne_zero
  have hp := ((hu.sub_const 2).mul (hv.pow 3)).const_mul
    (2 / (5 * ((Real.sqrt 3 : ℝ) : ℂ)))
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.reduceSub] at hp
  convert hp using 1
  · funext x
    dsimp only [lowerDegeneratePrimitive, Pi.mul_apply, Pi.pow_apply]
    ring
  · symm
    calc
      _ = (g * v t / (5 * ((Real.sqrt 3 : ℝ) : ℂ))) *
          (2 * v t ^ 2 + 3 * u t - 6) := by
        field_simp [hn, hc]
        ring
      _ = _ := by rw [hs]; field_simp; ring

lemma lowerRealPrimitive_continuous : Continuous lowerRealPrimitive := by
  unfold lowerRealPrimitive lowerDegeneratePrimitive
  exact (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)).mul
    (lowerRealAuxRoot_continuous.pow 3)

lemma lowerRealPrimitive_hasDerivAt {x : ℝ} (hx : x ≠ -3) :
    HasDerivAt lowerRealPrimitive (lowerRealRootCandidate x) x := by
  have hh := lowerDegeneratePrimitive_hasDerivAt
    ((hasDerivAt_id (x : ℂ)).comp_ofReal) (lowerRealAuxRoot_hasDerivAt hx)
    (lowerRealAuxRoot_square x) (lowerRealAuxRoot_ne_zero hx)
  change HasDerivAt (fun y : ℝ => lowerDegeneratePrimitive (y : ℂ) (lowerRealAuxRoot y))
    ((x : ℂ) * lowerRealAuxRoot x / ((Real.sqrt 3 : ℝ) : ℂ)) x
  simpa only [id_eq, mul_one] using hh

lemma lowerRealRootCandidate_continuous : Continuous lowerRealRootCandidate :=
  (Complex.continuous_ofReal.mul lowerRealAuxRoot_continuous).div_const _

lemma lowerRealRootCandidate_square (x : ℝ) :
    lowerRealRootCandidate x ^ 2 = nativeCubic (x : ℂ) 0 := by
  unfold lowerRealRootCandidate
  rw [div_pow, mul_pow, lowerRealAuxRoot_square, native_vertical_scale_sq]
  unfold nativeCubic
  ring

lemma lowerSqrt_square_upper_quadrant {z : ℂ} (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) :
    sqrt (z ^ 2) = z := by
  exact Complex.pow_cpow_ofNat_inv (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inr hi))
    (Complex.arg_le_pi_div_two_iff.mpr (Or.inl hr))

lemma lowerRealRootCandidate_coordinates (x : ℝ) :
    (lowerRealRootCandidate x).re = (x / Real.sqrt 3) * (lowerRealAuxRoot x).re ∧
      (lowerRealRootCandidate x).im = (x / Real.sqrt 3) * (lowerRealAuxRoot x).im := by
  have he : lowerRealRootCandidate x = ((x / Real.sqrt 3 : ℝ) : ℂ) * lowerRealAuxRoot x := by
    unfold lowerRealRootCandidate
    push_cast
    ring
  rw [he]
  simp

lemma lowerZeroScalarRoot_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    lowerZeroScalarRoot x = lowerRealRootCandidate x := by
  have hc : x / Real.sqrt 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx (Real.sqrt_nonneg _)
  have hre : 0 ≤ (-lowerRealRootCandidate x).re := by
    rw [Complex.neg_re, (lowerRealRootCandidate_coordinates x).1]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hc (lowerRealAuxRoot_nonneg x).1)
  have him : 0 ≤ (-lowerRealRootCandidate x).im := by
    rw [Complex.neg_im, (lowerRealRootCandidate_coordinates x).2]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hc (lowerRealAuxRoot_nonneg x).2)
  have he : sqrt (nativeCubic (x : ℂ) 0) = -lowerRealRootCandidate x := by
    calc
      _ = sqrt ((-lowerRealRootCandidate x) ^ 2) := by
        rw [neg_sq, lowerRealRootCandidate_square]
      _ = _ := lowerSqrt_square_upper_quadrant hre him
  simp only [lowerZeroScalarRoot, he, neg_neg]

lemma lowerZeroScalarRoot_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    lowerZeroScalarRoot x = -lowerRealRootCandidate x := by
  have hc : 0 ≤ x / Real.sqrt 3 := div_nonneg hx (Real.sqrt_nonneg _)
  have hre : 0 ≤ (lowerRealRootCandidate x).re := by
    rw [(lowerRealRootCandidate_coordinates x).1]
    exact mul_nonneg hc (lowerRealAuxRoot_nonneg x).1
  have him : 0 ≤ (lowerRealRootCandidate x).im := by
    rw [(lowerRealRootCandidate_coordinates x).2]
    exact mul_nonneg hc (lowerRealAuxRoot_nonneg x).2
  unfold lowerZeroScalarRoot
  rw [← lowerRealRootCandidate_square, lowerSqrt_square_upper_quadrant hre him]

lemma lowerZeroScalarRoot_continuous : Continuous lowerZeroScalarRoot := by
  have he : lowerZeroScalarRoot =
      fun x : ℝ => -lowerUpperSqrtFormula (nativeCubic (x : ℂ) 0) := by
    funext x
    apply congrArg Neg.neg
    exact lowerSqrt_eq_upperFormula (by
      simp [nativeCubic, Complex.mul_im, Complex.mul_re, pow_succ])
  rw [he]
  exact (lowerUpperSqrtFormula_continuous.comp (by unfold nativeCubic; fun_prop)).neg

lemma lowerLine_zero_integral_eq_scalar :
    (∫ t : ℝ in (0 : ℝ)..1, lowerLineRoot 0 (t : ℂ) * lowerLineVelocity (t : ℂ)) =
      ∫ x : ℝ in (-4 : ℝ)..1, lowerZeroScalarRoot x := by
  have hh := intervalIntegral.smul_integral_comp_mul_add (f := lowerZeroScalarRoot)
    (a := (0 : ℝ)) (b := 1) (5 : ℝ) (-4)
  rw [show (5 : ℝ) * 0 + -4 = -4 by ring,
    show (5 : ℝ) * 1 + -4 = 1 by ring] at hh
  rw [← hh, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  have he : lowerZeroScalarRoot (5 * t + -4) = lowerLineRoot 0 (t : ℂ) := by
    unfold lowerZeroScalarRoot lowerLineRoot
    rw [show (((5 * t + -4 : ℝ) : ℂ)) = lowerLineCoordinate (t : ℂ) by
      unfold lowerLineCoordinate; push_cast; ring]
  dsimp only
  rw [he]
  simp only [Complex.real_smul, Complex.ofReal_ofNat, lowerLineVelocity]
  ring

lemma lowerRealPrimitive_left_integral :
    (∫ x : ℝ in (-4 : ℝ)..0, lowerRealRootCandidate x) =
      lowerRealPrimitive 0 - lowerRealPrimitive (-4) := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-4 : ℝ) ≤ -3) lowerRealPrimitive_continuous.continuousOn
    (fun x hx => lowerRealPrimitive_hasDerivAt (by linarith [hx.2]))
    (lowerRealRootCandidate_continuous.intervalIntegrable (-4) (-3))
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-3 : ℝ) ≤ 0) lowerRealPrimitive_continuous.continuousOn
    (fun x hx => lowerRealPrimitive_hasDerivAt (by linarith [hx.1]))
    (lowerRealRootCandidate_continuous.intervalIntegrable (-3) 0)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (lowerRealRootCandidate_continuous.intervalIntegrable (-4) (-3))
    (lowerRealRootCandidate_continuous.intervalIntegrable (-3) 0)
  linear_combination -hsplit + h1 + h2

lemma lowerLine_zero_integral_endpoints :
    (∫ t : ℝ in (0 : ℝ)..1, lowerLineRoot 0 (t : ℂ) * lowerLineVelocity (t : ℂ)) =
      2 * lowerRealPrimitive 0 - lowerRealPrimitive (-4) - lowerRealPrimitive 1 := by
  rw [lowerLine_zero_integral_eq_scalar]
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (lowerZeroScalarRoot_continuous.intervalIntegrable (-4) 0)
    (lowerZeroScalarRoot_continuous.intervalIntegrable 0 1)
  have hl : (∫ x : ℝ in (-4 : ℝ)..0, lowerZeroScalarRoot x) =
      ∫ x : ℝ in (-4 : ℝ)..0, lowerRealRootCandidate x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-4 : ℝ) ≤ 0)] at hx
    exact lowerZeroScalarRoot_of_nonpos hx.2
  have hr : (∫ x : ℝ in (0 : ℝ)..1, lowerZeroScalarRoot x) =
      -(∫ x : ℝ in (0 : ℝ)..1, lowerRealRootCandidate x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact lowerZeroScalarRoot_of_nonneg hx.1
  have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) lowerRealPrimitive_continuous.continuousOn
    (fun x hx => lowerRealPrimitive_hasDerivAt (by linarith [hx.1]))
    (lowerRealRootCandidate_continuous.intervalIntegrable 0 1)
  rw [hl, hr, lowerRealPrimitive_left_integral, hp] at hs
  linear_combination -hs

lemma lowerRealPrimitive_zero : lowerRealPrimitive 0 = (-12 / 5 : ℂ) := by
  have hv : lowerRealAuxRoot 0 = ((Real.sqrt 3 : ℝ) : ℂ) := by
    simpa [lowerRealAuxRoot] using Complex.sqrt_of_nonneg (a := ((3 : ℝ) : ℂ)) (by
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 3))
  unfold lowerRealPrimitive lowerDegeneratePrimitive
  rw [hv, pow_succ, native_vertical_scale_sq]
  norm_num only [Complex.ofReal_zero]
  field_simp
  ring

end WP.Analysis.PainleveNativeLowerContour
