import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPlacement

/-! The common original logarithmic-height chart and its literal smooth
deck-coordinate changes. -/

noncomputable section
set_option autoImplicit false
open Function
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel

namespace WP.Spectral.RelativeGeodesic

/-- Horizontal position and logarithmic height on the actual upper
half-plane. -/
def originalLogHeightChart : ℍ ≃ₜ (ℝ × ℝ) where
  toFun z := (z.re,Real.log z.im)
  invFun w := logHeightPoint w.2 w.1
  left_inv z := UpperHalfPlane.ext_re_im rfl (Real.exp_log z.im_pos)
  right_inv w := Prod.ext rfl (Real.log_exp w.2)
  continuous_toFun := UpperHalfPlane.continuous_re.prodMk
    (continuous_iff_continuousAt.mpr fun z =>
      (Real.continuousAt_log z.im_ne_zero).comp UpperHalfPlane.continuous_im.continuousAt)
  continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)))

/-- Original log-height coordinates of a smoothly lifted map are smooth. -/
theorem contDiff_originalLogHeightChart_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}
    (q : E → ℍ) (hq : ContDiff ℝ k (fun s => (q s : ℂ))) :
    ContDiff ℝ k (fun s => originalLogHeightChart (q s)) :=
  (Complex.reCLM.contDiff.comp hq).prodMk ((Complex.imCLM.contDiff.comp hq).log (fun s => (q s).im_ne_zero))

/-- The literal inverse log-height lift is smooth in the ordinary
physical complex coordinates. -/
theorem contDiff_originalLogHeightChart_symm_complex {k : ℕ∞ω} :
    ContDiff ℝ k (fun w : ℝ × ℝ => (originalLogHeightChart.symm w : ℂ)) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd))

/-- Taking logarithmic height preserves regularity of the written
original lifted path. -/
theorem original_log_height_derivative_ne_zero
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun s => (q s : ℂ))) (t : ℝ)
    (ht : deriv (fun s => (q s : ℂ)) t ≠ 0) :
    deriv (fun s => originalLogHeightChart (q s)) t ≠ 0 := by
  let v (s : ℝ) := originalLogHeightChart (q s)
  have hv := (contDiff_originalLogHeightChart_comp q hq).differentiable (by simp) t
  have hC := (contDiff_originalLogHeightChart_symm_complex (k := ∞)).differentiable
    (by simp) (v t)
  have hComp := hC.hasFDerivAt.comp_hasDerivAt t hv.hasDerivAt
  have hId : (fun w : ℝ × ℝ => (originalLogHeightChart.symm w : ℂ)) ∘ v =
      fun s => (q s : ℂ) := funext fun s => congrArg UpperHalfPlane.coe (originalLogHeightChart.symm_apply_apply (q s))
  rw [hId] at hComp
  intro hZero
  apply ht
  rw [hComp.deriv]
  change fderiv ℝ (fun w : ℝ × ℝ => (originalLogHeightChart.symm w : ℂ)) (v t) (deriv v t) = 0
  rw [hZero,map_zero]

/-- The exact special-linear sheet change in the original log-height chart. -/
def originalLogHeightFrame (P : SL(2, ℝ)) (w : ℝ × ℝ) : ℝ × ℝ :=
  originalLogHeightChart (P • originalLogHeightChart.symm w)

/-- Sheet transitions are smoothly defined on the whole original
log-height plane. -/
theorem contDiff_originalLogHeightFrame (P : SL(2, ℝ)) :
    ContDiff ℝ ∞ (originalLogHeightFrame P) :=
  contDiff_originalLogHeightChart_comp (fun w => P • originalLogHeightChart.symm w)
    (contDiff_iff_contDiffAt.mpr fun _ =>
      contDiffAt_moebius_curve P (contDiff_originalLogHeightChart_symm_complex.contDiffAt))

end WP.Spectral.RelativeGeodesic
