import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourGeometry
import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedArcBoundaryCauchy
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The literal Kapaev saddle contour as a regular Cauchy arc on compact intervals. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Set
open PainleveCauchyActual

private lemma saddleD_contDiff_one : ContDiff ℝ 1 saddleD := by
  rw [contDiff_iff_contDiffAt]
  intro q
  unfold saddleD
  apply ContDiffAt.sqrt
  · fun_prop
  · positivity

private lemma saddleP_contDiff_one : ContDiff ℝ 1 saddleP := by
  have hD := saddleD_contDiff_one
  rw [contDiff_iff_contDiffAt]
  intro q
  unfold saddleP
  apply ContDiffAt.sqrt
  · fun_prop
  · have := saddleD_ge_one q
    positivity

private lemma saddlePDeriv_contDiff_one : ContDiff ℝ 1 saddlePDeriv := by
  have hD := saddleD_contDiff_one
  have hP := saddleP_contDiff_one
  have hPd (q : ℝ) : saddleP q ≠ 0 := by
    have := saddleP_ge_one q
    positivity
  have hDd (q : ℝ) : saddleD q ≠ 0 := by
    have := saddleD_ge_one q
    positivity
  have hp : ContDiff ℝ 1 (fun q : ℝ => (2 / 3 : ℝ) + (8 / 5 : ℝ) * q ^ 2) := by
    fun_prop
  have hf := hp.div hD hDd
  unfold saddlePDeriv
  exact (contDiff_id.mul (contDiff_const.add hf)).div hP hPd

private lemma saddleContourDeriv_contDiff_one (a : ℝ) :
    ContDiff ℝ 1 (saddleContourDeriv a) := by
  have hp : ContDiff ℝ 1 (fun q => (saddleP q : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp saddleP_contDiff_one
  have hpd : ContDiff ℝ 1 (fun q => (saddlePDeriv q : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp saddlePDeriv_contDiff_one
  have hx : ContDiff ℝ 1 (fun q : ℝ => (q : ℂ)) := Complex.ofRealCLM.contDiff
  have hV : ContDiff ℝ 1 saddleV := by
    unfold saddleV
    exact hp.sub (hx.mul contDiff_const)
  unfold saddleContourDeriv
  exact (contDiff_const.mul hV).mul (hpd.sub contDiff_const)

private lemma saddleContourDeriv_im_eq (a q : ℝ) :
    (saddleContourDeriv a q).im = -6 * a * (saddleP q + q * saddlePDeriv q) := by
  simp [saddleContourDeriv, saddleV, Complex.mul_im, Complex.mul_re]
  ring

/-- On the actual saddle contour, the imaginary derivative controls every
chord from below by the true positive scale. -/
theorem saddleContour_chord_lower {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    6 * a * |t - s| ≤ ‖saddleContour a t - saddleContour a s‖ := by
  let F (q : ℝ) := (saddleContour a q).im + 6 * a * q
  have hFD (q : ℝ) : HasDerivAt F (-6 * a * (saddleP q + q * saddlePDeriv q) + 6 * a) q := by
    have he : F = (fun t => (saddleContour a t).im) + (fun t => 6 * a * t) := rfl
    rw [he]
    simpa only [id_eq, mul_one] using
      (saddleContour_im_hasDerivAt a q).add ((hasDerivAt_id q).const_mul (6 * a))
  have hAnti : Antitone F := antitone_of_hasDerivAt_nonpos hFD fun q => by
    change -6 * a * (saddleP q + q * saddlePDeriv q) + 6 * a ≤ 0
    have hq : 1 ≤ saddleP q + q * saddlePDeriv q := by
      linarith [saddleP_ge_one q, saddlePDeriv_mul_nonneg q]
    have hn := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 6 * a)
    nlinarith only [hn]
  have hOrdered (u v : ℝ) (h : u ≤ v) :
      6 * a * (v - u) ≤ ‖saddleContour a v - saddleContour a u‖ := by
    have hi := hAnti h
    dsimp only [F] at hi
    have he : 6 * a * (v - u) ≤ -((saddleContour a v).im - (saddleContour a u).im) := by
      linarith
    apply he.trans
    rw [← sub_im]
    exact (neg_le_abs _).trans (abs_im_le_norm _)
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hOrdered s t h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, norm_sub_rev]
    exact hOrdered t s h

/-- The slope in the original parameter has the same quantitative lower bound. -/
theorem saddleContourDeriv_norm_lower {a : ℝ} (ha : 0 < a) (q : ℝ) :
    6 * a ≤ ‖saddleContourDeriv a q‖ := by
  have hq : 1 ≤ saddleP q + q * saddlePDeriv q := by
    linarith [saddleP_ge_one q, saddlePDeriv_mul_nonneg q]
  have hIm : 6 * a ≤ -(saddleContourDeriv a q).im := by
    rw [saddleContourDeriv_im_eq]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 6 * a) (sub_nonneg.mpr hq)]
  exact hIm.trans ((neg_le_abs _).trans (abs_im_le_norm _))

/-- Every compact segment of the actual saddle satisfies the original
regular-arc Cauchy hypotheses. -/
theorem exists_saddleContour_regularCauchyArc {a : ℝ} (ha : 0 < a) (l r : ℝ) :
    ∃ A : RegularCauchyArc l r, A.parameter = saddleContour a ∧
      A.derivative = saddleContourDeriv a ∧ A.chordConstant = 6 * a := by
  obtain ⟨L, hL⟩ := (saddleContourDeriv_contDiff_one a).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc l r) isCompact_Icc
  let A : RegularCauchyArc l r :=
    { parameter := saddleContour a
      derivative := saddleContourDeriv a
      chordConstant := 6 * a
      derivativeConstant := L
      chord_pos := by positivity
      derivative_nonneg := L.coe_nonneg
      measurable_parameter := (saddleContour_continuous a).measurable
      measurable_derivative := (saddleContourDeriv_contDiff_one a).continuous.measurable
      hasDerivAt := fun t _ => saddleContour_hasDerivAt a t
      derivative_lipschitz := by
        intro t ht s hs
        simpa only [dist_eq_norm, Real.norm_eq_abs] using hL.dist_le_mul t ht s hs
      chord_lower := fun x _ s _ => saddleContour_chord_lower ha x s }
  exact ⟨A, rfl, rfl, rfl⟩

end WP.Analysis.PainleveKapaevSaddleActual
