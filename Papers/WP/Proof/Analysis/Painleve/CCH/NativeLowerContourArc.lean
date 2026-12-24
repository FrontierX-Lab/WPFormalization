import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourGeometry

/-! An explicit reference root on the lower arc, corrected by a ratio in the
right half-plane. Neither a closed lift nor a monodromy condition is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeLowerContour
open Complex Set Filter PainleveNativeElliptic
open scoped Topology

def lowerArcAuxRadicand (z : ℂ) : ℂ :=
  5 / 2 + (3 / 2 : ℂ) * exp (((Real.pi : ℂ) * I) * z)

def lowerArcAuxRoot (z : ℂ) : ℂ :=
  exp (-((Real.pi : ℂ) * I) * z / 2) * sqrt (lowerArcAuxRadicand z)

def lowerArcReferenceRoot (z : ℂ) : ℂ :=
  -lowerArcCoordinate z * lowerArcAuxRoot z / ((Real.sqrt 3 : ℝ) : ℂ)

def lowerArcRoot (s z : ℂ) : ℂ := lowerArcReferenceRoot z * sqrt (lowerArcRatio s z)

lemma lowerArcAuxRadicand_real_pos (t : ℝ) : 0 < (lowerArcAuxRadicand (t : ℂ)).re := by
  have hn : ‖exp (((Real.pi : ℂ) * I) * (t : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hr := (abs_le.mp ((abs_re_le_norm
    (exp (((Real.pi : ℂ) * I) * (t : ℂ)))).trans_eq hn)).1
  norm_num [lowerArcAuxRadicand, Complex.mul_re] at ⊢
  linarith

lemma lowerArcAuxRoot_square (t : ℝ) :
    lowerArcAuxRoot (t : ℂ) ^ 2 = lowerArcCoordinate (t : ℂ) + 3 := by
  have hp : exp (-((Real.pi : ℂ) * I) * (t : ℂ) / 2) ^ 2 = lowerArcPhase (t : ℂ) := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  have hi : lowerArcPhase (t : ℂ) * exp (((Real.pi : ℂ) * I) * (t : ℂ)) = 1 := by
    unfold lowerArcPhase
    rw [← Complex.exp_add]
    simp
  have hs : sqrt (lowerArcAuxRadicand (t : ℂ)) ^ 2 = lowerArcAuxRadicand (t : ℂ) :=
    Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
  unfold lowerArcAuxRoot
  rw [mul_pow, hp, hs]
  unfold lowerArcAuxRadicand lowerArcCoordinate
  linear_combination (3 / 2 : ℂ) * hi

lemma lowerArcAuxRoot_ne_zero (t : ℝ) : lowerArcAuxRoot (t : ℂ) ≠ 0 := by
  intro he
  have hh := lowerArcAuxRoot_square t
  rw [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
  have hn := lowerArc_shift_norm_lower t
  rw [← hh, norm_zero] at hn
  norm_num at hn

lemma lowerArcReferenceRoot_square (t : ℝ) :
    lowerArcReferenceRoot (t : ℂ) ^ 2 = nativeCubic (lowerArcCoordinate (t : ℂ)) 0 := by
  unfold lowerArcReferenceRoot
  rw [div_pow, mul_pow, neg_sq, lowerArcAuxRoot_square, native_vertical_scale_sq]
  unfold nativeCubic
  ring

lemma lowerArcReferenceRoot_ne_zero (t : ℝ) : lowerArcReferenceRoot (t : ℂ) ≠ 0 := by
  intro he
  have hh := lowerArcReferenceRoot_square t
  rw [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
  exact lowerArc_cubic_zero_ne_zero t hh.symm

lemma lowerArcRoot_square (s : ℂ) (t : ℝ) :
    lowerArcRoot s (t : ℂ) ^ 2 = nativeCubic (lowerArcCoordinate (t : ℂ)) s := by
  have hs : sqrt (lowerArcRatio s (t : ℂ)) ^ 2 = lowerArcRatio s (t : ℂ) :=
    Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
  unfold lowerArcRoot
  rw [mul_pow, hs, lowerArcReferenceRoot_square]
  unfold lowerArcRatio
  field_simp [lowerArc_cubic_zero_ne_zero t]

lemma lowerArcRoot_ne_zero {s : ℂ} (hs : s ∈ lowerContourDomain) (t : ℝ) :
    lowerArcRoot s (t : ℂ) ≠ 0 := by
  apply mul_ne_zero (lowerArcReferenceRoot_ne_zero t)
  intro he
  have hh := Complex.cpow_nat_inv_pow (lowerArcRatio s (t : ℂ))
    (by norm_num : (2 : ℕ) ≠ 0)
  change sqrt (lowerArcRatio s (t : ℂ)) ^ 2 = _ at hh
  rw [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
  exact lowerArcRatio_ne_zero hs t hh.symm

lemma lowerArcRoot_real_analytic {s : ℂ} (hs : s ∈ lowerContourDomain) (t : ℝ) :
    AnalyticAt ℂ (lowerArcRoot s) (t : ℂ) := by
  have hu (z : ℂ) : AnalyticAt ℂ lowerArcCoordinate z := by
    unfold lowerArcCoordinate lowerArcPhase
    fun_prop
  have hw : AnalyticAt ℂ lowerArcAuxRadicand (t : ℂ) := by
    unfold lowerArcAuxRadicand
    fun_prop
  have hv : AnalyticAt ℂ lowerArcAuxRoot (t : ℂ) := by
    unfold lowerArcAuxRoot
    have he : AnalyticAt ℂ (fun z => exp (-((Real.pi : ℂ) * I) * z / 2))
        (t : ℂ) := by fun_prop
    exact he.mul
      ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _
        (Or.inl (lowerArcAuxRadicand_real_pos t))).comp hw)
  have hr : AnalyticAt ℂ lowerArcReferenceRoot (t : ℂ) := by
    unfold lowerArcReferenceRoot
    exact ((hu _).neg.mul hv).div_const
  have hF (q : ℂ) : AnalyticAt ℂ (fun z => nativeCubic (lowerArcCoordinate z) q) (t : ℂ) :=
    ((((hu _).pow 3).div_const (c := 3)).add ((hu _).pow 2)).add analyticAt_const
  have hq : AnalyticAt ℂ (lowerArcRatio s) (t : ℂ) :=
    (hF s).div (hF 0) (lowerArc_cubic_zero_ne_zero t)
  exact hr.mul ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _
    (Or.inl (lt_trans (by norm_num) (lowerArcRatio_real_lower hs t)))).comp hq)

lemma lowerArcRoot_real_continuous {s : ℂ} (hs : s ∈ lowerContourDomain) :
    Continuous (fun t : ℝ => lowerArcRoot s (t : ℂ)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (lowerArcRoot_real_analytic hs t).continuousAt.comp Complex.continuous_ofReal.continuousAt

lemma lowerArcAuxRoot_zero : lowerArcAuxRoot 0 = 2 := by
  have hs : sqrt (4 : ℂ) = 2 := by
    have hh := Complex.sqrt_of_nonneg (a := ((4 : ℝ) : ℂ)) (by
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 4))
    norm_num at hh
    exact hh
  norm_num [lowerArcAuxRoot, lowerArcAuxRadicand, hs]

lemma lowerArcAuxRoot_one : lowerArcAuxRoot 1 = -I := by
  unfold lowerArcAuxRoot lowerArcAuxRadicand
  rw [show -((Real.pi : ℂ) * I) * 1 / 2 = -((Real.pi : ℂ) / 2 * I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  norm_num [Complex.exp_pi_mul_I]

lemma lowerArcReferenceRoot_endpoints :
    lowerArcReferenceRoot 0 = -2 / ((Real.sqrt 3 : ℝ) : ℂ) ∧
      lowerArcReferenceRoot 1 = -4 * I / ((Real.sqrt 3 : ℝ) : ℂ) := by
  simp only [lowerArcReferenceRoot, lowerArc_endpoints.1, lowerArc_endpoints.2,
    lowerArcAuxRoot_zero, lowerArcAuxRoot_one]
  constructor <;> ring

end WP.Analysis.PainleveNativeLowerContour
