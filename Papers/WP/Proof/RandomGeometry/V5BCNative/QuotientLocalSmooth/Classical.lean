import Papers.WP.Proof.RandomGeometry.V5BCNative.LocalSmoothProposal.Target
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Smoothness of the original restricted hyperbolic isometry, obtained from
the distance formula in the original Poincaré coordinates. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped UpperHalfPlane Manifold ContDiff Topology

namespace WP.V5.Brownian.BC.Classical
open LocalSmoothProposal

private def anchorScore (q : ℍ) (z : ℂ) : ℝ :=
  ((z.re - q.re) ^ 2 + z.im ^ 2 + q.im ^ 2) / (2 * z.im * q.im)

private theorem anchorScore_coe (q z : ℍ) : anchorScore q z = Real.cosh (dist z q) :=
  (UpperHalfPlane.cosh_dist' z q).symm

private theorem anchorScore_contDiffAt (q : ℍ) {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (anchorScore q) z := by
  have hre : ContDiffAt ℝ ∞ Complex.re z := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ Complex.im z := Complex.imCLM.contDiff.contDiffAt
  refine (((hre.sub contDiffAt_const).pow 2).add (him.pow 2) |>.add contDiffAt_const).div
    ((contDiffAt_const.mul him).mul contDiffAt_const) ?_
  exact mul_ne_zero (mul_ne_zero two_ne_zero hz.ne') q.im_ne_zero

private def reciprocalHeight (b r s₀ sPlus sMinus : ℝ) : ℝ :=
  b * (sPlus + sMinus - 2 * s₀) / r ^ 2

private def horizontalRatio (a b r s₀ sPlus sMinus : ℝ) : ℝ :=
  b * (sMinus - sPlus) / (2 * r) + a * reciprocalHeight b r s₀ sPlus sMinus

private theorem reciprocalHeight_eq (z q : ℍ) {r : ℝ} (hr : r ≠ 0) :
    reciprocalHeight q.im r (anchorScore q z) (anchorScore (r +ᵥ q) z)
      (anchorScore ((-r) +ᵥ q) z) = 1 / z.im := by
  simp only [reciprocalHeight, anchorScore, UpperHalfPlane.vadd_re,
    UpperHalfPlane.vadd_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp [hr, q.im_ne_zero, z.im_ne_zero]
  ring

private theorem horizontalRatio_eq (z q : ℍ) {r : ℝ} (hr : r ≠ 0) :
    horizontalRatio q.re q.im r (anchorScore q z) (anchorScore (r +ᵥ q) z)
      (anchorScore ((-r) +ᵥ q) z) = z.re / z.im := by
  rw [horizontalRatio, reciprocalHeight_eq z q hr]
  simp only [anchorScore, UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp [hr, q.im_ne_zero, z.im_ne_zero]
  ring

private theorem two_horizontal_anchors {V : Set ℍ} (hV : IsOpen V) {q : ℍ} (hq : q ∈ V) :
    ∃ r : ℝ, 0 < r ∧ r +ᵥ q ∈ V ∧ (-r) +ᵥ q ∈ V := by
  have hcont : Continuous (fun t : ℝ ↦ t +ᵥ q) := by
    apply UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t : ℝ ↦ (t : ℂ) + (q : ℂ))
    exact Complex.continuous_ofReal.add continuous_const
  have hpre : {t : ℝ | t +ᵥ q ∈ V} ∈ 𝓝 0 :=
    hcont.continuousAt.preimage_mem_nhds (hV.mem_nhds (by simpa using hq))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hh : 0 < r / 2 := half_pos hr
  refine ⟨r / 2, hh, hball ?_, hball ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh]
    exact half_lt_self hr
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh]
    exact half_lt_self hr

private theorem smooth_coe_real :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℍ → ℂ) :=
  fun _ ↦ contMDiffAt_extChartAt

private theorem smooth_ofComplex_real {z : ℂ} (hz : 0 < z.im) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ UpperHalfPlane.ofComplex z := by
  obtain ⟨hcont, hdiff⟩ := contMDiffAt_iff.mp
    (UpperHalfPlane.contMDiffAt_ofComplex (n := ∞) hz)
  exact contMDiffAt_iff.mpr ⟨hcont, hdiff.restrict_scalars ℝ⟩

/-- Hyperbolic distances to three horizontal target points recover the original
coordinates smoothly. The coordinates use the given restricted isometry. -/
private theorem smooth_open_isometry
    (U V : Set ℍ) (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ᵢ V) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (extendOpenIsometry U V e) U := by
  intro z hz
  let q : ℍ := (e ⟨z, hz⟩).val
  have hq : q ∈ V := (e ⟨z, hz⟩).property
  obtain ⟨r, hr, hp, hm⟩ := two_horizontal_anchors hV hq
  let q₀ : V := ⟨q, hq⟩
  let qPlus : V := ⟨r +ᵥ q, hp⟩
  let qMinus : V := ⟨(-r) +ᵥ q, hm⟩
  let p₀ : ℍ := (e.symm q₀).val
  let pPlus : ℍ := (e.symm qPlus).val
  let pMinus : ℍ := (e.symm qMinus).val
  let H (w : ℂ) := reciprocalHeight q.im r
    (anchorScore p₀ w) (anchorScore pPlus w) (anchorScore pMinus w)
  let R (w : ℂ) := horizontalRatio q.re q.im r
    (anchorScore p₀ w) (anchorScore pPlus w) (anchorScore pMinus w)
  let coord (w : ℂ) : ℂ := (R w / H w : ℝ) + (1 / H w : ℝ) * Complex.I
  have hScores (w : ℍ) (hw : w ∈ U) (p : V) :
      anchorScore (e.symm p).val w = anchorScore p.val (e ⟨w, hw⟩).val := by
    rw [anchorScore_coe, anchorScore_coe]
    change Real.cosh (dist (⟨w, hw⟩ : U) (e.symm p)) =
      Real.cosh (dist (e ⟨w, hw⟩) p)
    rw [← e.dist_eq, e.apply_symm_apply]
  have hH (w : ℍ) (hw : w ∈ U) : H w = 1 / (e ⟨w, hw⟩).val.im := by
    dsimp only [H, p₀, pPlus, pMinus]
    rw [hScores w hw q₀, hScores w hw qPlus, hScores w hw qMinus]
    exact reciprocalHeight_eq _ q hr.ne'
  have hR (w : ℍ) (hw : w ∈ U) :
      R w = (e ⟨w, hw⟩).val.re / (e ⟨w, hw⟩).val.im := by
    dsimp only [R, p₀, pPlus, pMinus]
    rw [hScores w hw q₀, hScores w hw qPlus, hScores w hw qMinus]
    exact horizontalRatio_eq _ q hr.ne'
  have hCoord (w : ℍ) (hw : w ∈ U) : coord w = ((e ⟨w, hw⟩).val : ℂ) := by
    let w' : ℍ := (e ⟨w, hw⟩).val
    have hi : w'.im ≠ 0 := w'.im_ne_zero
    apply Complex.ext
    · change (coord w).re = w'.re
      simp only [coord, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [hH w hw, hR w hw]
      field_simp [hi]
      rfl
    · change (coord w).im = w'.im
      simp only [coord, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
      rw [hH w hw]
      field_simp [hi]
      rfl
  have h₀ := anchorScore_contDiffAt p₀ z.im_pos
  have hPlus := anchorScore_contDiffAt pPlus z.im_pos
  have hMinus := anchorScore_contDiffAt pMinus z.im_pos
  have hHd : ContDiffAt ℝ ∞ H (z : ℂ) := by
    change ContDiffAt ℝ ∞ (fun w ↦ reciprocalHeight q.im r
      (anchorScore p₀ w) (anchorScore pPlus w) (anchorScore pMinus w)) (z : ℂ)
    unfold reciprocalHeight
    exact (contDiffAt_const.mul ((hPlus.add hMinus).sub (contDiffAt_const.mul h₀))).div_const _
  have hRd : ContDiffAt ℝ ∞ R (z : ℂ) := by
    change ContDiffAt ℝ ∞ (fun w ↦ horizontalRatio q.re q.im r
      (anchorScore p₀ w) (anchorScore pPlus w) (anchorScore pMinus w)) (z : ℂ)
    unfold horizontalRatio
    exact ((contDiffAt_const.mul (hMinus.sub hPlus)).div_const _).add (contDiffAt_const.mul hHd)
  have hHnz : H z ≠ 0 := by rw [hH z hz]; exact one_div_ne_zero ((e ⟨z, hz⟩).val.im_ne_zero)
  have hcd : ContDiffAt ℝ ∞ coord (z : ℂ) := by
    change ContDiffAt ℝ ∞ (fun w ↦ (R w / H w : ℝ) + (1 / H w : ℝ) * Complex.I) (z : ℂ)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hRd.div hHd hHnz)).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_const.div hHd hHnz)).mul
        contDiffAt_const)
  have hPos : 0 < (coord (z : ℂ)).im := by
    rw [hCoord z hz]
    exact (e ⟨z, hz⟩).val.im_pos
  have hSmooth := (smooth_ofComplex_real hPos).comp z
    (hcd.contMDiffAt.comp z (smooth_coe_real z))
  refine (hSmooth.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hU.mem_nhds hz] with w hw
  change extendOpenIsometry U V e w = UpperHalfPlane.ofComplex (coord (w : ℂ))
  rw [hCoord w hw, UpperHalfPlane.ofComplex_apply]
  simp [extendOpenIsometry, hw]

theorem published_local_poincare_smooth : LocalSmoothIsometryTarget := by
  intro U V hU hV e
  exact ⟨smooth_open_isometry U V hU hV e, smooth_open_isometry V U hV hU e.symm⟩

end WP.V5.Brownian.BC.Classical
