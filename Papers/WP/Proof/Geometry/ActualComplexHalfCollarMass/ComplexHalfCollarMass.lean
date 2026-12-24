import Papers.WP.Proof.Geometry.ActualTrimmedPoincare.ActualAmbientTrimmedRestriction
import Papers.WP.Proof.Geometry.ActualFermiCollar.HalfCollarMass

/-! The physical free-waist radial mass estimate applies to the original
complex function by exact real/imaginary energy addition, with coefficient
four unchanged. The outer trace vanishes; no waist condition is imposed. -/

noncomputable section

open Set MeasureTheory

namespace WP.V5.Stage1.FermiCollar

theorem complex_halfCollar_mass_le_four_energy (ell R : ℝ) (hell : 0 ≤ ell) (hR : 0 ≤ R)
    (u du : ℝ → ℂ) (huc : Continuous u) (hdc : Continuous du)
    (hdu : ∀ r, HasDerivAt u (du r) r) (huR : u R = 0) :
    (∫ r in 0..R, ell * Real.cosh r * ‖u r‖ ^ 2) ≤
      4 * ∫ r in 0..R, ell * Real.cosh r * ‖du r‖ ^ 2 := by
  have hre := halfCollar_mass_le_four_energy ell R hell hR
    (fun r => (u r).re) (fun r => (du r).re)
    (Complex.continuous_re.comp huc) (Complex.continuous_re.comp hdc)
    (fun r => (Complex.reCLM.hasFDerivAt).comp_hasDerivAt r (hdu r))
    (by rw [huR]; rfl)
  have him := halfCollar_mass_le_four_energy ell R hell hR
    (fun r => (u r).im) (fun r => (du r).im)
    (Complex.continuous_im.comp huc) (Complex.continuous_im.comp hdc)
    (fun r => (Complex.imCLM.hasFDerivAt).comp_hasDerivAt r (hdu r))
    (by rw [huR]; rfl)
  unfold halfCollarMass halfCollarRadialEnergy at hre him
  have hweight : Continuous (fun r => ell * Real.cosh r) :=
    continuous_const.mul Real.continuous_cosh
  have hur : IntervalIntegrable (fun r => ell * Real.cosh r * (u r).re ^ 2) volume 0 R :=
    (hweight.mul ((Complex.continuous_re.comp huc).pow 2)).intervalIntegrable 0 R
  have hui : IntervalIntegrable (fun r => ell * Real.cosh r * (u r).im ^ 2) volume 0 R :=
    (hweight.mul ((Complex.continuous_im.comp huc).pow 2)).intervalIntegrable 0 R
  have hdr : IntervalIntegrable (fun r => ell * Real.cosh r * (du r).re ^ 2) volume 0 R :=
    (hweight.mul ((Complex.continuous_re.comp hdc).pow 2)).intervalIntegrable 0 R
  have hdi : IntervalIntegrable (fun r => ell * Real.cosh r * (du r).im ^ 2) volume 0 R :=
    (hweight.mul ((Complex.continuous_im.comp hdc).pow 2)).intervalIntegrable 0 R
  simp_rw [Complex.sq_norm, Complex.normSq_apply, ← pow_two, mul_add]
  rw [intervalIntegral.integral_add hur hui, intervalIntegral.integral_add hdr hdi]
  linarith

end WP.V5.Stage1.FermiCollar
