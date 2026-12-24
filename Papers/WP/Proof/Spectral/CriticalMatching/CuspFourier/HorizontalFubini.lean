import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.PhysicalPeriodMeasure

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CuspFourier
open Set MeasureTheory Filter

/-- Genuine product-integrability permits Fubini. The source Fourier-zero
condition is at ALL positive physical heights; the arbitrary atlas tail
cutoff is not inserted into its domain. The Ico/Icc seam change is null. -/
theorem horizontal_zero_weighted_band (F : ℝ × ℝ → ℂ) (a b : ℝ) (ha : 0<a)
    (hI : Integrable (fun p : ℝ × ℝ => ((1/p.2^2:ℝ):ℂ)*F p)
      (((volume : Measure ℝ).restrict (Ico 0 1)).prod (volume.restrict (Icc a b))))
    (hzero : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ioi 0),
      (∫ x in Icc (0:ℝ) 1,F (x,y))=0) :
    (∫ p : ℝ × ℝ,((1/p.2^2:ℝ):ℂ)*F p
      ∂((volume : Measure ℝ).restrict (Ico 0 1)).prod (volume.restrict (Icc a b)))=0 := by
  rw [integral_prod_symm _ hI]
  apply integral_eq_zero_of_ae
  have hle : (volume : Measure ℝ).restrict (Icc a b)≤volume.restrict (Ioi 0) :=
    Measure.restrict_mono (fun _ hx => ha.trans_le hx.1) le_rfl
  filter_upwards [hzero.filter_mono (ae_mono hle)] with y hy
  rw [integral_const_mul,restrict_Ico_eq_restrict_Icc,hy,mul_zero]
  rfl

end WP.V5.Stage1.CuspFourier
