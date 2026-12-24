module

public import Papers.WP.Proof.Analysis.PlanarRegularity.WirtingerDerivatives
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Tactic.Positivity

/-! The planar Cauchy kernel and its smooth regularizations. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Complex MeasureTheory Set
open scoped Topology ContDiff ComplexConjugate

namespace WP.Analysis.PlanarRegularity

def cauchyKernel (z : ℂ) : ℂ := z⁻¹

def cauchyKernelRegularized (ε : ℝ) (z : ℂ) : ℂ :=
  conj z / ((normSq z + ε ^ 2 : ℝ) : ℂ)

def cauchyDensity (z : ℂ) : ℝ := 2 / (1 + normSq z) ^ 2

theorem locallyIntegrable_cauchyKernel : LocallyIntegrable cauchyKernel volume := by
  apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp)
  · exact Filter.Eventually.of_forall fun z => by
      simp [cauchyKernel, Real.rpow_neg_one]
  · exact measurable_inv.aestronglyMeasurable

private theorem regularized_eq_mul (ε : ℝ) :
    cauchyKernelRegularized ε =
      (⇑(conjCLE : ℂ →L[ℝ] ℂ)) *
        ((⇑ofRealCLM) ∘ (fun r : ℝ => r⁻¹) ∘ fun z : ℂ => normSq z + ε ^ 2) := by
  funext z
  have hz : (conjCLE : ℂ →L[ℝ] ℂ) z = conj z := conjCLE_apply z
  simp only [cauchyKernelRegularized, Pi.mul_apply, Function.comp_apply, hz,
    ofRealCLM_apply, div_eq_mul_inv, ofReal_inv]

theorem contDiff_cauchyKernelRegularized {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (cauchyKernelRegularized ε) := by
  have hd (z : ℂ) : (normSq z + ε ^ 2 : ℝ) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (normSq_nonneg _) (sq_pos_of_ne_zero hε)).ne'
  have hdSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => normSq z + ε ^ 2) := by
    have hr : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => z.re) := reCLM.contDiff
    have hi : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => z.im) := imCLM.contDiff
    simpa only [normSq_apply] using
      ((hr.mul hr).add (hi.mul hi)).add (contDiff_const (c := ε ^ 2))
  have hConj : ContDiff ℝ (⊤ : ℕ∞) (⇑(conjCLE : ℂ →L[ℝ] ℂ)) := conjCLE.contDiff
  have hInv : ContDiff ℝ (⊤ : ℕ∞) ((fun r : ℝ => r⁻¹) ∘ fun z : ℂ => normSq z + ε ^ 2) :=
    hdSmooth.inv hd
  rw [regularized_eq_mul]
  exact hConj.mul (ofRealCLM.contDiff.comp hInv)

theorem norm_regularized_le (ε : ℝ) (z : ℂ) :
    ‖cauchyKernelRegularized ε z‖ ≤ ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, cauchyKernelRegularized]
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hq : 0 < normSq z + ε ^ 2 := by
    rw [normSq_eq_norm_sq]
    positivity
  rw [cauchyKernelRegularized, norm_div, norm_conj, norm_real, Real.norm_of_nonneg hq.le]
  apply (div_le_iff₀ hq).mpr
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hp).mpr
  rw [normSq_eq_norm_sq]
  nlinarith

theorem tendsto_regularized (z : ℂ) :
    Filter.Tendsto (fun ε => cauchyKernelRegularized ε z) (𝓝 0) (𝓝 (cauchyKernel z)) := by
  by_cases hz : z = 0
  · simp [hz, cauchyKernelRegularized, cauchyKernel]
  have hd : ((normSq z : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (normSq_pos.mpr hz).ne'
  have hF : ContinuousAt (fun ε : ℝ => conj z / ((normSq z + ε ^ 2 : ℝ) : ℂ)) 0 :=
    continuousAt_const.div (by fun_prop) (by simpa using hd)
  have hEq : conj z / (((normSq z + (0 : ℝ)^2 : ℝ) : ℂ)) = cauchyKernel z := by
    rw [show normSq z + (0 : ℝ)^2 = normSq z by simp, cauchyKernel, Complex.inv_def z,
      div_eq_mul_inv, ofReal_inv]
  simpa only [cauchyKernelRegularized, hEq] using hF.tendsto

private theorem hasFDerivAt_squared_norm (z : ℂ) :
    HasFDerivAt (fun x : ℂ => normSq x)
      (((2 : ℝ) * z.re) • reCLM + ((2 : ℝ) * z.im) • imCLM) z := by
  have hRe : HasFDerivAt (fun w : ℂ => w.re) reCLM z := reCLM.hasFDerivAt
  have hIm : HasFDerivAt (fun w : ℂ => w.im) imCLM z := imCLM.hasFDerivAt
  convert (hRe.mul hRe).add (hIm.mul hIm) using 1
  · exact funext normSq_apply
  · simp only [two_mul, add_smul]

theorem dbar_cauchyKernelRegularized {ε : ℝ} (hε : ε ≠ 0) (z : ℂ) :
    dbar (cauchyKernelRegularized ε) z =
      ((2 * ε ^ 2 / (normSq z + ε ^ 2) ^ 2 : ℝ) : ℂ) := by
  let d := (normSq z + ε ^ 2 : ℝ)
  have hd : d ≠ 0 := (add_pos_of_nonneg_of_pos (normSq_nonneg _)
    (sq_pos_of_ne_zero hε)).ne'
  let L := ((2 : ℝ) * z.re) • reCLM + ((2 : ℝ) * z.im) • imCLM
  have hden : HasFDerivAt (fun x : ℂ => normSq x + ε ^ 2) L z :=
    (hasFDerivAt_squared_norm z).add_const (ε ^ 2)
  have hinv := (hasDerivAt_inv hd).comp_hasFDerivAt z hden
  have hC := ofRealCLM.hasFDerivAt.comp z hinv
  have hq := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.mul hC
  have hD (v : ℂ) : fderiv ℝ (cauchyKernelRegularized ε) z v =
      conj z * ((-((d ^ 2)⁻¹) * L v : ℝ) : ℂ) + (d : ℂ)⁻¹ * conj v := by
    rw [regularized_eq_mul, hq.fderiv]
    simp [Function.comp_def, d, smul_eq_mul]
  have h₁ : L 1 = 2 * z.re := by simp [L]
  have hI : L I = 2 * z.im := by simp [L]
  have hz : (z.re : ℂ) + (z.im : ℂ) * I = z := Complex.re_add_im z
  have hsq : I ^ 2 = -1 := I_sq
  have hn : (normSq z : ℂ) = z * conj z := (Complex.mul_conj z).symm
  have hc : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  unfold dbar
  rw [hD 1, hD I, h₁, hI]
  simp only [map_one, conj_I, ofReal_neg, ofReal_mul, ofReal_inv, ofReal_div, ofReal_pow,
    ofReal_ofNat, mul_one]
  calc
    _ = (2 : ℂ) * (d : ℂ)⁻¹ - 2 * ((d : ℂ)^2)⁻¹ *
          ((z.re : ℂ) + (z.im : ℂ) * I) * conj z := by
      linear_combination -((d : ℂ)⁻¹) * hsq
    _ = _ := by
      rw [hz, mul_assoc (2 * ((d : ℂ)^2)⁻¹) z, ← hn]
      change 2 * (d : ℂ)⁻¹ - 2 * ((d : ℂ)^2)⁻¹ * (normSq z : ℂ) =
        (2 * (ε : ℂ) ^ 2) / (d : ℂ)^2
      have he : (d : ℂ) = (normSq z : ℂ) + (ε : ℂ) ^ 2 := by simp [d]
      field_simp [hc]
      rw [he]
      ring

theorem cauchyDensity_pos (z : ℂ) : 0 < cauchyDensity z := by
  have hn := normSq_nonneg z
  unfold cauchyDensity
  positivity

theorem continuous_cauchyDensity : Continuous cauchyDensity := by
  unfold cauchyDensity
  refine continuous_const.div ((continuous_const.add continuous_normSq).pow 2) ?_
  intro z
  have hn := normSq_nonneg z
  positivity

theorem integrable_cauchyDensity : Integrable cauchyDensity := by
  have hProd : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)
      (volume.prod volume) :=
    integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  have hMajor : Integrable (fun z : ℂ => 2 * ((1 + z.re ^ 2)⁻¹ * (1 + z.im ^ 2)⁻¹)) := by
    apply Integrable.const_mul _ 2
    exact MeasurePreserving.integrable_comp_of_integrable
      Complex.volume_preserving_equiv_real_prod hProd
  apply hMajor.mono' continuous_cauchyDensity.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (cauchyDensity_pos z).le, cauchyDensity, normSq_apply]
  have hpos : 0 < (1 + z.re ^ 2) * (1 + z.im ^ 2) := by positivity
  have hsq : (1 + z.re ^ 2) * (1 + z.im ^ 2) ≤ (1 + (z.re ^ 2 + z.im ^ 2)) ^ 2 := by
    nlinarith [sq_nonneg (z.re ^ 2 + z.im ^ 2), mul_nonneg (sq_nonneg z.re) (sq_nonneg z.im)]
  rw [← mul_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) hpos (by simpa only [pow_two] using hsq)

theorem cauchyDensity_integral_pos : 0 < ∫ z : ℂ, cauchyDensity z := by
  apply integral_pos_of_integrable_nonneg_nonzero continuous_cauchyDensity
    integrable_cauchyDensity (fun z => (cauchyDensity_pos z).le)
  exact (cauchyDensity_pos 0).ne'

end WP.Analysis.PlanarRegularity
