import Papers.WP.Proof.Analysis.Painleve.CCH.NativeCircleRootFree

/-! A concrete closed reference lift, with the negative imaginary base
branch matching arg P=3pi at u=-4 on the real negative energy interval.
No winding-number or closed-lift existence premise is used. -/
noncomputable section
namespace WP.Analysis.PainleveNativeCircle
open Complex Set Filter PainleveNativeElliptic
open scoped Topology

def circleReferenceRadicand (z : ℂ) : ℂ :=
  4 + (8 / 3 : ℂ) * circlePhase z - (5 / 4 : ℂ) / circlePhase z ^ 2

def circleReferenceRoot (z : ℂ) : ℂ := -I * circlePhase z * sqrt (circleReferenceRadicand z)

lemma circleReferenceRadicand_identity (z : ℂ) :
    circlePhase z ^ 2 * circleReferenceRadicand z =
      -nativeCubic (circleCoordinate z) circleReference := by
  unfold circleReferenceRadicand nativeCubic circleCoordinate circleReference
  field_simp [circlePhase_ne_zero z]
  ring

lemma circleReferenceRadicand_real_re (t : ℝ) :
    (circleReferenceRadicand (t : ℂ)).re =
      21 / 4 + (8 / 3 : ℝ) * (circlePhase (t : ℂ)).re -
        (5 / 2 : ℝ) * (circlePhase (t : ℂ)).re ^ 2 := by
  have hi := Complex.inv_eq_conj (circlePhase_real_norm t)
  have hn := congrArg (fun x : ℝ => x ^ 2) (circlePhase_real_norm t)
  rw [Complex.sq_norm, Complex.normSq_apply] at hn
  unfold circleReferenceRadicand
  simp only [div_eq_mul_inv, ← inv_pow, hi]
  norm_num [pow_two, Complex.mul_re, Complex.mul_im] at hn ⊢
  nlinarith

/-- A uniform positive real part on the entire reference circle. -/
theorem circleReferenceRadicand_real_lower (t : ℝ) :
    (1 / 12 : ℝ) ≤ (circleReferenceRadicand (t : ℂ)).re := by
  have hn : |(circlePhase (t : ℂ)).re| ≤ 1 := by
    simpa only [circlePhase_real_norm] using abs_re_le_norm (circlePhase (t : ℂ))
  rw [circleReferenceRadicand_real_re]
  have ha := (abs_le.mp hn).1
  have hb := (abs_le.mp hn).2
  have hm : 0 ≤ ((circlePhase (t : ℂ)).re + 1) *
      (31 - 15 * (circlePhase (t : ℂ)).re) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma circleReferenceRadicand_real_slit (t : ℝ) :
    circleReferenceRadicand (t : ℂ) ∈ slitPlane :=
  Or.inl (lt_of_lt_of_le (by norm_num) (circleReferenceRadicand_real_lower t))

lemma circleReferenceRoot_square (z : ℂ) :
    circleReferenceRoot z ^ 2 = nativeCubic (circleCoordinate z) circleReference := by
  have hs (w : ℂ) : sqrt w ^ 2 = w :=
    Complex.cpow_nat_inv_pow w (by norm_num : (2 : ℕ) ≠ 0)
  unfold circleReferenceRoot
  rw [mul_pow, mul_pow, hs]
  have hi := circleReferenceRadicand_identity z
  norm_num
  linear_combination -hi

lemma circleReferenceRoot_real_ne_zero (t : ℝ) : circleReferenceRoot (t : ℂ) ≠ 0 := by
  intro hz
  have hh := circleReferenceRoot_square (t : ℂ)
  rw [hz, zero_pow (by omega : 2 ≠ 0)] at hh
  exact circle_cubic_parameter_ne_zero circleReference_mem t hh.symm

lemma circleReferenceRadicand_analytic (z : ℂ) : AnalyticAt ℂ circleReferenceRadicand z := by
  exact (analyticAt_const.add (analyticAt_const.mul (circlePhase_analytic z))).sub
    (analyticAt_const.div ((circlePhase_analytic z).pow 2)
      (pow_ne_zero 2 (circlePhase_ne_zero z)))

lemma circleReferenceRoot_real_analytic (t : ℝ) :
    AnalyticAt ℂ circleReferenceRoot (t : ℂ) := by
  have hs := differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _
    (circleReferenceRadicand_real_slit t)
  exact ((analyticAt_const.mul (circlePhase_analytic _)).mul
    (hs.comp (f := circleReferenceRadicand) (circleReferenceRadicand_analytic _)))

lemma circleReferenceRoot_periodic (z : ℂ) :
    circleReferenceRoot (z + 1) = circleReferenceRoot z := by
  simp only [circleReferenceRoot, circleReferenceRadicand, circlePhase_periodic]

lemma circleReferenceRoot_zero : circleReferenceRoot 0 = -I * sqrt (65 / 12 : ℂ) := by
  norm_num [circleReferenceRoot, circleReferenceRadicand, circlePhase_zero]

end WP.Analysis.PainleveNativeCircle
