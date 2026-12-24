import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeGreenAbelRelativeDiagonal
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualHolomorphicDominatedIntegral
import Mathlib.Analysis.Complex.Convex

/-! The physical free identity contribution extends holomorphically on
the whole original half plane after the exact diagonal subtraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory Filter
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private theorem norm_complex_exp_sub_exp_le_of_nonpos_re {a b : ℂ} (ha : a.re ≤ 0) (hb : b.re ≤ 0) :
    ‖Complex.exp a - Complex.exp b‖ ≤ ‖a - b‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) (f := Complex.exp) (C := 1)
    (s := {z : ℂ | z.re ≤ 0}) (fun z _ => (Complex.hasDerivAt_exp z).differentiableAt)
    (fun z hz => by
      rw [(Complex.hasDerivAt_exp z).hasFDerivAt.fderiv]
      change ‖ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp z)‖ ≤ 1
      rw [ContinuousLinearMap.norm_toSpanSingleton,Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hz)
    (convex_halfSpace_re_le 0) hb ha
  simpa only [one_mul] using h

/-- Relative identity term on zero radius, using the original Abel
normalization. Its value does not depend on a surface or a chart. -/
def freeGreenAbelHolomorphicDiagonalIntegrand (s w : ℂ) (x : ℝ) : ℂ :=
  let u := greenAbelTransverseDistance 0 x
  2 * (Complex.exp (-(s - 1 / 2) * (u : ℂ)) -
    Complex.exp (-(w - 1 / 2) * (u : ℂ))) / (Real.sinh u : ℂ)

def freeGreenAbelHolomorphicDiagonal (w s : ℂ) : ℂ :=
  (((2 * Real.pi * Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    ∫ x in Ioi (0 : ℝ), freeGreenAbelHolomorphicDiagonalIntegrand s w x

private theorem norm_freeGreenAbelHolomorphicDiagonalIntegrand_le (s w : ℂ) (x : ℝ)
    (hs : 1 / 2 ≤ s.re) (hw : 1 / 2 ≤ w.re) (hx : 0 < x) :
    ‖freeGreenAbelHolomorphicDiagonalIntegrand s w x‖ ≤
      (2 * ‖s - w‖ + 4) * (1 + x ^ 2)⁻¹ := by
  let u := greenAbelTransverseDistance 0 x
  let a := -(s - 1 / 2) * (u : ℂ)
  let b := -(w - 1 / 2) * (u : ℂ)
  let F := ‖freeGreenAbelHolomorphicDiagonalIntegrand s w x‖
  have hu := greenAbelTransverseDistance_pos 0 x hx
  have hSinh := Real.sinh_pos_iff.mpr hu
  have hRe (z : ℂ) (hz : 1 / 2 ≤ z.re) : (-(z - 1 / 2) * (u : ℂ)).re ≤ 0 := by
    have he : ((1 : ℂ) / 2).re = (1 / 2 : ℝ) := by norm_num [Complex.div_re]
    simp only [Complex.mul_re,Complex.neg_re,Complex.sub_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,he]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
  have ha : a.re ≤ 0 := hRe s hs
  have hb : b.re ≤ 0 := hRe w hw
  have hEq : F * Real.sinh u = 2 * ‖Complex.exp a - Complex.exp b‖ := by
    change ‖2 * (Complex.exp a - Complex.exp b) / (Real.sinh u : ℂ)‖ * Real.sinh u = _
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hSinh,
      show ‖(2 : ℂ)‖ = 2 by norm_num,div_mul_cancel₀ _ hSinh.ne']
  have hLips : ‖Complex.exp a - Complex.exp b‖ ≤ ‖s - w‖ * u := by
    have h := norm_complex_exp_sub_exp_le_of_nonpos_re ha hb
    have he : a - b = -(s - w) * (u : ℂ) := by dsimp only [a,b]; ring
    rwa [he,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu] at h
  have hNear : F ≤ 2 * ‖s - w‖ := by
    apply (mul_le_mul_iff_left₀ hSinh).mp
    rw [hEq]
    calc
      _ ≤ 2 * (‖s - w‖ * u) := mul_le_mul_of_nonneg_left hLips (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr hu.le) (by positivity)
  have hFar : F * x ^ 2 ≤ 4 := by
    have hDiff : ‖Complex.exp a - Complex.exp b‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [Complex.norm_exp,Complex.norm_exp]
      linarith [Real.exp_le_one_iff.mpr ha,Real.exp_le_one_iff.mpr hb]
    calc
      _ ≤ F * Real.sinh u := mul_le_mul_of_nonneg_left
        (sq_le_sinh_greenAbelTransverseDistance 0 x hx) (norm_nonneg _)
      _ = _ := hEq
      _ ≤ 4 := by linarith
  change F ≤ _
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1 + x^2)).mpr
  rw [mul_add,mul_one]
  exact add_le_add hNear hFar

/-- The original relative free diagonal has a holomorphic extension for
all spectral arguments with real part greater than one half. -/
theorem freeGreenAbelHolomorphicDiagonal_analytic (w : ℂ) (hw : 1 / 2 ≤ w.re) :
    AnalyticOnNhd ℂ (freeGreenAbelHolomorphicDiagonal w) {s : ℂ | 1 / 2 < s.re} := by
  intro z hz
  let r := (z.re - 1 / 2) / 2
  have hz' : (1 / 2 : ℝ) < z.re := hz
  have hr : 0 < r := by dsimp [r]; linarith
  have hS (s : ℂ) (hs : s ∈ ball z r) : (1 / 2 : ℝ) ≤ s.re := by
    have hD := (abs_le.mp (Complex.abs_re_le_norm (s - z))).1
    have hb : ‖s - z‖ < r := mem_ball_iff_norm.mp hs
    rw [Complex.sub_re] at hD
    dsimp [r] at hb
    linarith
  let F (s : ℂ) (x : ℝ) := freeGreenAbelHolomorphicDiagonalIntegrand s w x
  let B (x : ℝ) := (2 * (r + ‖z - w‖) + 4) * (1 + x ^ 2)⁻¹
  have hMeas (s : ℂ) : Measurable (F s) := by
    let U : ℝ → ℝ := fun x => greenAbelTransverseDistance 0 x
    have hU : Continuous U := continuous_greenAbelTransverseDistance.comp
      (continuous_const.prodMk continuous_id)
    change Measurable (fun x : ℝ =>
      (2 : ℂ) * (Complex.exp (-(s - 1 / 2) * (U x : ℂ)) -
        Complex.exp (-(w - 1 / 2) * (U x : ℂ))) / (Real.sinh (U x) : ℂ))
    apply Measurable.div
    · exact (by fun_prop : Continuous (fun x : ℝ =>
        (2 : ℂ) * (Complex.exp (-(s - 1 / 2) * (U x : ℂ)) -
          Complex.exp (-(w - 1 / 2) * (U x : ℂ))))).measurable
    · exact (Complex.continuous_ofReal.comp (Real.continuous_sinh.comp hU)).measurable
  have hHolo (x : ℝ) : Differentiable ℂ (fun s => F s x) := by
    unfold F freeGreenAbelHolomorphicDiagonalIntegrand
    fun_prop
  have hB : Integrable B := integrable_inv_one_add_sq.const_mul _
  have hI := WP.Analysis.differentiableOn_integral_of_holomorphic_dominated
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (U := ball z r) (bound := B) isOpen_ball
    (fun s => (hMeas s).aestronglyMeasurable)
    (Eventually.of_forall fun x => (hHolo x).differentiableOn)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      have htri : ‖s - w‖ ≤ ‖s - z‖ + ‖z - w‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (s - z) (z - w)
      have hsD := htri.trans (add_le_add (mem_ball_iff_norm.mp hs).le le_rfl)
      exact (norm_freeGreenAbelHolomorphicDiagonalIntegrand_le s w x (hS s hs) hw hx).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hB.integrableOn
  exact analyticAt_const.mul ((hI.analyticOnNhd isOpen_ball) z (mem_ball_self hr))

/-- This holomorphic function restricts to the exact original continuous
diagonal at every pair of real initial resolvent arguments. -/
theorem freeGreenAbelHolomorphicDiagonal_eq_actual_initial (s w : ℝ)
    (hs : 1 < s) (hw : 1 < w) (c : ℂ)
    (hc : ContinuousOn (Function.update (fun r : ℝ =>
      freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c) (Ici 0)) :
    freeGreenAbelHolomorphicDiagonal (w : ℂ) (s : ℂ) = c := by
  rw [original_free_green_relative_diagonal_eq_transverse s w hs hw c hc,
    freeGreenAbelHolomorphicDiagonal,Complex.ofReal_mul]
  have hEq :
      ((∫ x in Ioi (0 : ℝ), greenAbelTransverseIntegrand s 0 x -
        greenAbelTransverseIntegrand w 0 x : ℝ) : ℂ) =
      ∫ x in Ioi (0 : ℝ), ((greenAbelTransverseIntegrand s 0 x -
        greenAbelTransverseIntegrand w 0 x : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun x => greenAbelTransverseIntegrand s 0 x - greenAbelTransverseIntegrand w 0 x)).symm
  rw [hEq]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  unfold freeGreenAbelHolomorphicDiagonalIntegrand greenAbelTransverseIntegrand
  simp only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_exp,Complex.ofReal_ofNat,Complex.ofReal_one]
  ring

end WP.V5.Spectral.SchulzeExact
