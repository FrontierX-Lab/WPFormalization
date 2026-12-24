import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalChartAdjointProfiles

/-! The Fourier basis itself lifts to explicit smooth fixed physical
profiles, so every localized reduced diagonal can use the same chart. -/

noncomputable section
set_option autoImplicit false

open Complex Filter Set MeasureTheory UnitAddTorus
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

local instance normalChartProfileHaarMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The original torus Fourier mode in the affine upper-plane chart. -/
def affinePhysicalFourierProfile (c : ℂ) (δ : ℝ) (j : Fin 2 → ℤ) (z : ℂ) : ℂ :=
  exp (2 * Real.pi * I * (j 0 : ℂ) * ((z.re-c.re)/δ : ℝ)) *
    exp (2 * Real.pi * I * (j 1 : ℂ) * ((z.im-c.im)/δ : ℝ))

theorem contDiff_affinePhysicalFourierProfile (c : ℂ) (δ : ℝ) (j : Fin 2 → ℤ) :
    ContDiff ℝ ∞ (affinePhysicalFourierProfile c δ j) := by
  have hRe : ContDiff ℝ ∞ (fun z : ℂ => (z.re-c.re)/δ) :=
    (Complex.reCLM.contDiff.sub contDiff_const).div_const δ
  have hIm : ContDiff ℝ ∞ (fun z : ℂ => (z.im-c.im)/δ) :=
    (Complex.imCLM.contDiff.sub contDiff_const).div_const δ
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hRe)).cexp).mul
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hIm)).cexp)

/-- The affine Fourier formula is the exact original Hilbert basis
representative after measured half-open square readout. -/
theorem squareFourierBasis_ae_affinePhysicalProfile (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (j : Fin 2 → ℤ) :
    (mFourierBasis (d := Fin 2) j) =ᵐ[squareTorusMeasure]
      affinePhysicalFourierProfile c δ j ∘ affinePhysicalSquare c δ ∘
        compactTorusSquareReadout := by
  rw [coe_mFourierBasis]
  filter_upwards [coeFn_mFourierLp (d := Fin 2) 2 j] with t ht
  rw [ht]
  let x := compactTorusSquareReadout t
  let w := (measurableEquivPiIoc (fun _ : Fin 2 => 0) t).val
  have hx : x = (w 0,w 1) := rfl
  have hw (i : Fin 2) : ((w i : ℝ) : UnitAddCircle) = t i := by
    exact (AddCircle.equivIoc 1 0).symm_apply_apply (t i)
  have hR (p : ℝ × ℝ) : ((affinePhysicalSquare c δ p).re-c.re)/δ = p.1 := by
    have he : (affinePhysicalSquare c δ p).re = c.re + δ*p.1 := by
      simp only [affinePhysicalSquare,Complex.add_re,Complex.smul_re,Complex.one_re,
        Complex.I_re,smul_eq_mul,mul_one,mul_zero,add_zero]
    rw [he,add_sub_cancel_left,mul_div_cancel_left₀ _ hδ.ne']
  have hI (p : ℝ × ℝ) : ((affinePhysicalSquare c δ p).im-c.im)/δ = p.2 := by
    have he : (affinePhysicalSquare c δ p).im = c.im + δ*p.2 := by
      simp only [affinePhysicalSquare,Complex.add_im,Complex.smul_im,Complex.one_im,
        Complex.I_im,smul_eq_mul,mul_one,mul_zero,add_zero]
    rw [he,add_sub_cancel_left,mul_div_cancel_left₀ _ hδ.ne']
  change mFourier j t = affinePhysicalFourierProfile c δ j (affinePhysicalSquare c δ x)
  rw [affinePhysicalFourierProfile,hR,hI,hx]
  simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,← hw 0,← hw 1,
    fourier_coe_apply,Complex.ofReal_one,div_one]

end WP.V5.Spectral.SchulzeExact
